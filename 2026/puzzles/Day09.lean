import Std.Data.HashMap
import Std.Data.HashSet

import Aoc
import puzzles.Utils

namespace Day09

inductive Direction where
| U
| D
| L
| R
| X
deriving Repr, DecidableEq, Hashable

def Direction.rank : Direction → Nat
  | .U => 0
  | .D => 1
  | .L => 2
  | .R => 3
  | .X => 4

def Direction.opposite : Direction → Direction
  | .U => .D
  | .D => .U
  | .L => .R
  | .R => .L
  | .X => .X

inductive Symbol where
| Block
| Path (a : Direction) (b : Direction) (h : a.rank < b.rank ∨ b = Direction.X)
deriving Repr

def Symbol.to_us (s : Symbol) : Nat :=
  match s with
  | Path Direction.U Direction.D _ => 2
  | Path Direction.L Direction.R _ => 3
  | Path Direction.D Direction.R _ => 5
  | Path Direction.D Direction.L _ => 7
  | Path Direction.U Direction.R _ => 11
  | Path Direction.U Direction.L _ => 13
  | _ => 0

def Symbol.from_char? (c : Char) : Option Symbol :=
  match c with
  | '#' => some Symbol.Block
  | '.' => some (Symbol.Path Direction.X Direction.X (by decide))
  | '|' => some (Symbol.Path Direction.U Direction.D (by decide))
  | '-' => some (Symbol.Path Direction.L Direction.R (by decide))
  | 'F' => some (Symbol.Path Direction.D Direction.R (by decide))
  | '7' => some (Symbol.Path Direction.D Direction.L (by decide))
  | 'L' => some (Symbol.Path Direction.U Direction.R (by decide))
  | 'J' => some (Symbol.Path Direction.U Direction.L (by decide))
  | _ => none

theorem Direction.rank_ne {a b : Direction} (h : a ≠ b) : a.rank ≠ b.rank := by
  cases a <;> cases b <;> simp_all [Direction.rank]

def Symbol.from_directions (d1 : Direction) (d2 : Direction) (h : d1 ≠ d2) : Symbol :=
  if h1 : d1.rank < d2.rank ∨ d2 = Direction.X then
    Symbol.Path d1 d2 h1
  else
    have hne := Direction.rank_ne h
    have hnlt : ¬ d1.rank < d2.rank := λ hlt => h1 (Or.inl hlt)
    Symbol.Path d2 d1 (Or.inl (by omega))

def Symbol.known_ends : Symbol → Array Direction
  | Symbol.Path a b _ => Array.filter (λ e => e != Direction.X) #[a, b]
  | Symbol.Block => #[]

abbrev Board (rows cols : Nat) := Utils.Grid2' Symbol rows cols
abbrev Pos (rows cols : Nat) := Utils.Grid2'.Pos rows cols

abbrev UnknownsAndBorders (rows cols : Nat) := Std.HashMap (Pos rows cols) (Std.HashSet Direction)
abbrev Ends (rows cols : Nat) := Std.HashMap (Pos rows cols) (Pos rows cols × Nat)

section
variable {rows cols : Nat}

def neighbor? (pos : Pos rows cols) (d : Direction) : Option (Pos rows cols) :=
  let (r, c) := pos
  match d with
  | Direction.U => if hlt : 0 < r.val then some (Fin.mk (r.val - 1) (by omega), c) else none
  | Direction.D => if hlt : r.val + 1 < rows then some (Fin.mk (r.val + 1) hlt, c) else none
  | Direction.L => if hlt : 0 < c.val then some (r, Fin.mk (c.val - 1) (by omega)) else none
  | Direction.R => if hlt : c.val + 1 < cols then some (r, Fin.mk (c.val + 1) hlt) else none
  | Direction.X => none

def get_neighbors (pos : Pos rows cols) : List (Pos rows cols) :=
  List.filterMap (neighbor? pos) [Direction.U, Direction.D, Direction.L, Direction.R]

def is_blocked_by_neighbor (g : Board rows cols) (pos : Pos rows cols) (d : Direction) : Bool :=
  match neighbor? pos d with
  | none => true
  | some n =>
      let back := Direction.opposite d
      match Utils.Grid2'.get g n with
      | Symbol.Block => true
      | Symbol.Path a b _ => b != Direction.X && a != back && b != back

def is_neighbor_pointing_in (g : Board rows cols) (pos : Pos rows cols) (d : Direction) : Bool :=
  match neighbor? pos d with
  | none => false
  | some n =>
      let back := Direction.opposite d
      match Utils.Grid2'.get g n with
      | Symbol.Block => false
      | Symbol.Path a b _ => a == back || b == back

def get_blocked_borders_from_pos (g : Board rows cols) (pos : Pos rows cols) : Std.HashSet Direction :=
  Std.HashSet.filter (λ direction => is_blocked_by_neighbor g pos direction) {Direction.U, Direction.D, Direction.L, Direction.R}

def get_neighbors_pointing_in (g : Board rows cols) (pos : Pos rows cols) : Std.HashSet Direction :=
  Std.HashSet.filter (λ direction => is_neighbor_pointing_in g pos direction) {Direction.U, Direction.D, Direction.L, Direction.R}

def Ends.link (ends : Ends rows cols) (a : Pos rows cols) (b : Pos rows cols) : Ends rows cols :=
  match ends[a]?, ends[b]? with
  | some (a', len_a), some (b', len_b) =>
      let ends' := Std.HashMap.erase (Std.HashMap.erase ends a) b
      Std.HashMap.insert (Std.HashMap.insert ends' a' (b', len_a + len_b)) b' (a', len_a + len_b)
  | _, _ => ends

def Ends.closes_early (ends : Ends rows cols) (total_loop_cells : Nat) (a : Pos rows cols) (b : Pos rows cols) : Bool :=
  match ends[a]? with
  | some (other, size) => other == b && size != total_loop_cells
  | none => false

def is_connected (g : Board rows cols) (pos : Pos rows cols) (d : Direction) : Bool :=
  (Symbol.known_ends (Utils.Grid2'.get g pos)).contains d || is_neighbor_pointing_in g pos d

def update (g : Board rows cols) (ends : Ends rows cols) (total_loop_cells : Nat) (is_loop : Bool)
    (unknowns : UnknownsAndBorders rows cols) (pos : Pos rows cols) : UnknownsAndBorders rows cols :=
  match Utils.Grid2'.get g pos with
  | Symbol.Path _ Direction.X _ =>
      let blocked := get_blocked_borders_from_pos g pos
      let closes (d : Direction) : Bool :=
        match neighbor? pos d with
        | none => false
        | some n => Ends.closes_early ends total_loop_cells pos n
      let closing : Std.HashSet Direction := Std.HashSet.filter
        (λ d => is_loop && !(is_connected g pos d) && closes d)
        ({Direction.U, Direction.D, Direction.L, Direction.R} : Std.HashSet Direction)
      Std.HashMap.insert unknowns pos (Std.HashSet.insertMany blocked closing)
  | _ => Std.HashMap.erase unknowns pos

def get_initial_ends (g : Board rows cols) : Ends rows cols :=
  let lone := Utils.Grid2'.fold g (λ acc pos e =>
    match e with
    | Symbol.Block => acc
    | _ => Std.HashMap.insert acc pos (pos, 1)) {}
  Utils.Grid2'.fold g (λ acc pos _ =>
    List.foldl (λ acc d =>
      match neighbor? pos d with
      | some n => if is_connected g pos d then Ends.link acc pos n else acc
      | none => acc) acc [Direction.D, Direction.R]) lone

def count_traces (g : Board rows cols) : Nat :=
  Utils.Grid2'.fold g (λ acc _ e => match e with | Symbol.Block => acc | _ => acc + 1) 0

def get_unknown_blocked_borders (g : Board rows cols) (ends : Ends rows cols) (total_loop_cells : Nat) (is_loop : Bool) : UnknownsAndBorders rows cols :=
  Utils.Grid2'.fold g (λ acc pos _ => update g ends total_loop_cells is_loop acc pos) {}

def fill_pos_with_connections (g : Board rows cols) (pos : Pos rows cols) (dirs : Std.HashSet Direction) : Board rows cols :=
  match Utils.Grid2'.get g pos with
  | Symbol.Block => g
  | current =>
      let ends := Std.HashSet.toArray (Std.HashSet.insertMany dirs current.known_ends)
      let new? : Option Symbol :=
        match ends with
        | #[d] => if h : d ≠ Direction.X then some (Symbol.from_directions d Direction.X h) else none
        | #[d1, d2] => if h : d1 ≠ d2 then some (Symbol.from_directions d1 d2 h) else none
        | _ => none
      match new? with
      | some s => Utils.Grid2'.set g pos s
      | none => g

def num_ends_known_at (g : Board rows cols) (pos : Pos rows cols) : Nat :=
  Array.size (Symbol.known_ends (Utils.Grid2'.get g pos))

def deduce_at (g : Board rows cols) (unknowns : UnknownsAndBorders rows cols) (pos : Pos rows cols) : Board rows cols :=
  match unknowns[pos]? with
  | some blocked =>
      let pointing_neighbors := get_neighbors_pointing_in g pos
      let non_blocked_neighbors := Std.HashSet.filter (λ d => !(Std.HashSet.contains blocked d)) {Direction.U, Direction.D, Direction.L, Direction.R}
      if Std.HashSet.size pointing_neighbors == 2 then
        fill_pos_with_connections g pos pointing_neighbors
      else if Std.HashSet.size non_blocked_neighbors == 2 then
        fill_pos_with_connections g pos non_blocked_neighbors
      else
        fill_pos_with_connections g pos pointing_neighbors
  | none => g

def link_new_ends (g g' : Board rows cols) (ends : Ends rows cols) (pos : Pos rows cols) : Ends rows cols × List (Pos rows cols) :=
  let before := Symbol.known_ends (Utils.Grid2'.get g pos)
  let after := Symbol.known_ends (Utils.Grid2'.get g' pos)
  Array.foldl (λ (ends, far_ends) d =>
    if Array.contains before d || is_neighbor_pointing_in g pos d then
      (ends, far_ends)
    else
      match neighbor? pos d with
      | none => (ends, far_ends)
      | some n =>
          let new_far := match ends[pos]?, ends[n]? with
            | some (a', _), some (b', _) => [a', b']
            | _, _ => []
          (Ends.link ends pos n, new_far ++ far_ends)) (ends, []) after

def resolve_grid (g : Board rows cols) (unknowns : UnknownsAndBorders rows cols) (ends : Ends rows cols)
    (total_loop_cells : Nat) (is_loop : Bool) (unresolved : List (Pos rows cols)) : Nat → Board rows cols
  | 0 => g
  | i + 1 =>
      match unresolved with
      | [] => g
      | next :: rest =>
        if !(Std.HashMap.contains unknowns next) then
          resolve_grid g unknowns ends total_loop_cells is_loop rest i
        else
          let g' := deduce_at g unknowns next
          if num_ends_known_at g' next > num_ends_known_at g next then
            let (ends', far_ends) := link_new_ends g g' ends next
            let neighbors := get_neighbors next
            let touched := next :: neighbors ++ far_ends
            let unknowns' := List.foldl (update g' ends' total_loop_cells is_loop) unknowns touched
            resolve_grid g' unknowns' ends' total_loop_cells is_loop (neighbors ++ far_ends ++ rest) i
          else
            resolve_grid g unknowns ends total_loop_cells is_loop rest i

def solve_grid (g : Board rows cols) (is_loop : Bool) : Board rows cols :=
  let ends := get_initial_ends g
  let total := count_traces g
  let unknowns := get_unknown_blocked_borders g ends total is_loop
  let cells := rows * cols
  resolve_grid g unknowns ends total is_loop unknowns.keys (cells + (12 * cells) + 1)

def get_time_to_print (g : Board rows cols) : Nat :=
  Utils.Grid2'.fold g (λ acc (r, c) e => (1 + r.val + 1000 * c.val) * (Symbol.to_us e) + acc) 0

end

def parse (input : String) : Option (Utils.Grid2 Symbol) :=
  let trimmed := String.Slice.toString (String.trimAscii input)
  let lines := List.toArray (String.splitOn trimmed "\n")
  let grid_chars := Array.map (λ line => (Utils.str_to_arr line)) lines

  let arr? : Option (Utils.Array2 Symbol) := Array.mapM (λ r => (Array.mapM (λ c => Symbol.from_char? c) r)) grid_chars
  Option.bind arr? Utils.Array2.toGrid2

def part1 (input : String) : Nat :=
  let parsed? := parse input

  match parsed? with
  | none => 0
  | some grid2 =>
      get_time_to_print (solve_grid grid2.grid false)

def part2 (input : String) : Nat :=
  let parsed? := parse input

  match parsed? with
  | none => 0
  | some grid2 =>
      get_time_to_print (solve_grid grid2.grid true)

def sample1 := "F-7
|#|
L-J"

def sample2 := "..........
.|.F..|...
..|....-..
...L.F-..J
L...#...-.
.....-...|
..7#L..|..
|.........
..||..-.-.
.........."

def sample3 := "F-7#F7
L.....
F..JF.
L..7..
F.....
L-J#LJ"

def puzzle : Puzzle where
  day := 9
  part1 := Part.simple part1 [(sample1, 50104), (sample2, 1853455)]
  part2 := Part.simple part2 [(sample2, 2663193), (sample3, 662985)]

end Day09
