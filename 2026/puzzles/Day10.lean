import Init.Data.Queue
import Std.Data.HashSet

import Aoc
import puzzles.Utils

namespace Day10

inductive Direction where
| U
| D
| L
| R
deriving Repr, DecidableEq, Hashable

inductive Symbol where
| Path      -- .
| Crystal   -- #
| Robot     -- @
| Shelter   -- S
deriving Repr

def Symbol.from_char? (c : Char) : Option Symbol :=
  match c with
  | '.' => some Symbol.Path
  | '#' => some Symbol.Crystal
  | '@' => some Symbol.Robot
  | 'S' => some Symbol.Shelter
  | _ => none

abbrev Board (rows : Nat) (cols : Nat) := Utils.Grid2' Symbol rows cols
abbrev Pos (rows : Nat) (cols : Nat) := Utils.Grid2'.Pos rows cols
abbrev State (rows : Nat) (cols : Nat) := Array (Pos rows cols)

abbrev OpenSet (rows : Nat) (cols : Nat) := Std.HashMap Nat (Array (State rows cols))

section
variable {rows cols : Nat}

def OpenSet.add (open_set : OpenSet rows cols) (f : Nat) (s : State rows cols) : OpenSet rows cols :=
  Std.HashMap.alter open_set f (λ bucket? => some (Array.push (Option.getD bucket? #[]) s))

def neighbor? (pos : Pos rows cols) (d : Direction) : Option (Pos rows cols) :=
  let (r, c) := pos
  match d with
  | Direction.U => if hlt : 0 < r.val then some (Fin.mk (r.val - 1) (by omega), c) else none
  | Direction.D => if hlt : r.val + 1 < rows then some (Fin.mk (r.val + 1) hlt, c) else none
  | Direction.L => if hlt : 0 < c.val then some (r, Fin.mk (c.val - 1) (by omega)) else none
  | Direction.R => if hlt : c.val + 1 < cols then some (r, Fin.mk (c.val + 1) hlt) else none

def is_open (s : Symbol) : Bool :=
  match s with
  | Symbol.Crystal => false
  | _ => true

def is_shelter (s : Symbol) : Bool :=
  match s with
  | Symbol.Shelter => true
  | _ => false

def bfs_distance (g : Board rows cols) (queue : Std.Queue (Pos rows cols)) (visited : Std.HashMap (Pos rows cols) Nat) : Nat → Std.HashMap (Pos rows cols) Nat
  | 0 => visited
  | i + 1 =>
      match Std.Queue.dequeue? queue with
      | none => visited
      | some (p, rest) =>
          let dp := Std.HashMap.getD visited p 0
          let (queue', visited') := List.foldl (λ (queue_acc, visited_acc) d =>
            match neighbor? p d with
            | some n =>
                if Std.HashMap.contains visited_acc n || !(is_open (Utils.Grid2'.get g n)) then (queue_acc, visited_acc)
                else (Std.Queue.enqueue n queue_acc, Std.HashMap.insert visited_acc n (dp + 1))
            | none => (queue_acc, visited_acc)
          ) (rest, visited) [Direction.U, Direction.D, Direction.L, Direction.R]
          bfs_distance g queue' visited' i

def get_robots (g : Board rows cols) : Array (Pos rows cols) :=
  Utils.Grid2'.fold g (λ acc pos e =>
    match e with
    | Symbol.Robot => Array.push acc pos
    | _ => acc
  ) #[]

def take_step (g : Board rows cols) (s : State rows cols) (d : Direction) : State rows cols :=
  Array.map (λ p =>
    match neighbor? p d with
    | some n =>
        if is_open (Utils.Grid2'.get g n) then
          n
        else
          p
    | none => p
  ) s

def get_distances_from_shelter (g : Board rows cols) : Std.HashMap (Pos rows cols) Nat :=
  let shelters := Utils.Grid2'.fold g (λ acc pos e =>
    if is_shelter e then
      pos :: acc
    else
      acc
  ) []
  let queue := Std.Queue.enqueueAll shelters Std.Queue.empty
  let dists := Std.HashMap.ofList (List.map (λ p => (p, 0)) shelters)
  bfs_distance g queue dists (rows * cols + 1)

def get_lower_bound (dists : Std.HashMap (Pos rows cols) Nat) (s : State rows cols) : Nat :=
  Array.foldl (λ acc p => Nat.max acc (Std.HashMap.getD dists p 0)) 0 s

def is_done (g : Board rows cols) (s : State rows cols) : Bool :=
  Array.all s (λ p => is_shelter (Utils.Grid2'.get g p))

def a_star_iter (g : Board rows cols) (dists : Std.HashMap (Pos rows cols) Nat) (open_set : OpenSet rows cols) (g_score : Std.HashMap (State rows cols) Nat) (f : Nat) : Nat → Option Nat
  | 0 => none
  | i + 1 =>
      let bucket := Std.HashMap.getD open_set f #[]
      let open_set := Std.HashMap.erase open_set f
      match Array.back? bucket with
      | none =>
          if Std.HashMap.isEmpty open_set then
            none
          else
            a_star_iter g dists open_set g_score (f + 1) i
      | some current =>
          let rest := Array.pop bucket
          let open_set := if Array.isEmpty rest then open_set else Std.HashMap.insert open_set f rest
          let g_current := Std.HashMap.getD g_score current 0
          if f > g_current + get_lower_bound dists current then
            a_star_iter g dists open_set g_score f i
          else if is_done g current then
            some g_current
          else
            let (open_set', g_score') := List.foldl (λ (open_set, g_score) d =>
              let neighbor := take_step g current d
              let tentative_g_score := g_current + 1
              let better : Bool := match g_score[neighbor]? with
                | some g_neighbor => tentative_g_score < g_neighbor
                | none => true
              if better then
                (OpenSet.add open_set (tentative_g_score + get_lower_bound dists neighbor) neighbor,
                Std.HashMap.insert g_score neighbor tentative_g_score)
              else
                (open_set, g_score)
            ) (open_set, g_score) [Direction.U, Direction.D, Direction.L, Direction.R]
            a_star_iter g dists open_set' g_score' f i

def get_shortest_broadcast (g : Board rows cols) : Option Nat :=
  let dists := get_distances_from_shelter g
  let start := get_robots g
  let f0 := get_lower_bound dists start
  let open_cells := Utils.Grid2'.fold g (λ acc _ e => if is_open e then acc + 1 else acc) 0
  let states := open_cells ^ start.size
  a_star_iter g dists (OpenSet.add {} f0 start) (Std.HashMap.ofList [(start, 0)]) f0 (5 * states + 2)

end

def parse_region (input : String) : Option (Utils.Grid2 Symbol) :=
  let lines := List.toArray (String.splitOn input "\n")
  let grid_chars := Array.map (λ line => (Utils.str_to_arr line)) lines

  let arr? : Option (Utils.Array2 Symbol) := Array.mapM (λ r => (Array.mapM (λ c => Symbol.from_char? c) r)) grid_chars
  Option.bind arr? Utils.Array2.toGrid2

def parse (input : String) : Option (Array (Utils.Grid2 Symbol)) :=
  let trimmed := String.Slice.toString (String.trimAscii input)
  let regions := List.toArray (String.splitOn trimmed "\n\n")
  Array.mapM (λ region => parse_region region) regions

def part1 (input : String) : Nat :=
  let parsed? := parse input

  match parsed? with
  | none => 0
  | some regions =>
      Array.foldl (λ acc_region region =>
        let robots := get_robots region.grid
        let dist := get_distances_from_shelter region.grid
        let dirs_sum := Array.foldl (λ acc_robot robot_pos => acc_robot + Std.HashMap.getD dist robot_pos 0) 0 robots
        acc_region * dirs_sum
      ) 1 regions

def part2 (input : String) : Nat :=
  let parsed? := parse input

  match parsed? with
  | none => 0
  | some regions =>
      Array.foldl (λ acc_region region =>
        acc_region * Option.getD (get_shortest_broadcast region.grid) 0
      ) 1 regions

def sample1 := "###################
#@#...#@....#@....#
#.#.#.#.###.#.#####
#...#.#.#.#.#.#...#
#.#####.#.#.#.#.#.#
#....S#...#S#...#S#
###################

#########################
#@..#.#@....#@..#.#@....#
#.###.#.#####.#.#.#####.#
#.....#.#...#.#.#.#.#...#
#####.#.#.###.###.#.#.###
#....S#....S#....S#....S#
#########################

#########################
#@..#...#@....#.#@......#
#.#.#.#.#.#####.#.#.#####
#.#...#.#.#.....#.#.....#
#.#######.#.###.#.#####.#
#...#...#.#...#.#.#...#.#
#.#.#.###.###.#.#.###.#.#
#.#....S#.....#S#...#..S#
#########################"

def puzzle : Puzzle where
  day := 10
  part1 := Part.simple part1 [(sample1, 48384)]
  part2 := Part.simple part2 [(sample1, 21 * 16 * 34)]

end Day10
