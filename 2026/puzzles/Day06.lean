import Init.Data.Queue
import Std.Data.HashMap
import Std.Data.HashSet

import Aoc

namespace Day06

abbrev Graph := Std.HashMap Nat (Std.HashSet Nat) × Std.HashSet Nat
abbrev Coord := Nat × Nat
abbrev CoordI := Int × Int

def count_unvisited (V : Array Nat) (visited : Std.HashSet Nat) : Nat :=
  Array.countP (λ x => !(Std.HashSet.contains visited x)) V

def Std.Queue.Size {α : Type u} (q : Std.Queue α) : Nat :=
  (List.length q.eList) + (List.length q.dList)

theorem Std.Queue.size_dequeue? {α : Type u} {q rest : Std.Queue α} {v : α} (h : Std.Queue.dequeue? q = some (v, rest)) : Std.Queue.Size rest < Std.Queue.Size q := by
  unfold Std.Queue.dequeue? at h
  unfold Std.Queue.Size
  split at h
  · grind
  · split at h
    · grind
    · rename_i hr
      have := congrArg List.length hr
      grind

theorem List.countP_lt_of {α : Type} {p q : α → Bool} {l : List α} (hle : ∀ x ∈ l, p x = true → q x = true) (x : α) (hx : x ∈ l) (hq : q x = true) (hp : p x = false) : List.countP p l < List.countP q l := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    have hmono : List.countP p ys ≤ List.countP q ys :=
      List.countP_mono_left (λ z hz => hle z (List.mem_cons_of_mem y hz))
    grind

theorem count_unvisited_insert (V : Array Nat) (visited : Std.HashSet Nat) (v : Nat) (hv : v ∈ V) (hnot : Std.HashSet.contains visited v = false) : count_unvisited V (Std.HashSet.insert visited v) < count_unvisited V visited := by
  unfold count_unvisited
  rw [← Array.countP_toList, ← Array.countP_toList]
  refine List.countP_lt_of ?_ v ?_ ?_ ?_
  · intro x _ hx
    grind
  · simpa using hv
  · simp [hnot]
  · simp

def bfs_step (g : Graph) (queue : Std.Queue Nat) (visited : Std.HashSet Nat) (order : Array Nat) : Array Nat :=
  match _hq : Std.Queue.dequeue? queue with
  | none => order
  | some (v, rest) =>
    if _h : Std.HashSet.contains visited v = false ∧ v ∈ Std.HashSet.toList g.2 then
      let neighbors := Std.HashMap.getD g.1 v {}
      bfs_step g (Std.Queue.enqueueAll (Std.HashSet.toList neighbors) rest) (Std.HashSet.insert visited v) (Array.push order v)
    else
      bfs_step g rest visited order
  termination_by (count_unvisited (Std.HashSet.toArray g.2) visited, Std.Queue.Size queue)
  decreasing_by
    · apply Prod.Lex.left
      refine count_unvisited_insert _ _ _ ?_ _h.1
      exact Std.HashSet.mem_toArray.mpr (Std.HashSet.mem_toList.mp _h.2)
    · apply Prod.Lex.right
      exact Std.Queue.size_dequeue? _hq

def bfs (g : Graph) (start : List Nat) : Array Nat :=
  bfs_step g (Std.Queue.enqueueAll start Std.Queue.empty) {} #[]

def get_corners (g : Graph) : List Nat :=
  Std.HashMap.fold (λ acc v edges =>
    if Std.HashSet.size edges == 2 then
      List.cons v acc
    else
      acc
  ) [] g.1

def parse_line (line : String) : Option (Nat × Array Nat) :=
    let args := String.splitOn line "-"
    match args with
    | [n, m] =>
        let outs := List.toArray (String.splitOn m ",")

        Option.bind (String.toNat? n) (λ node =>
          Option.bind (Array.mapM String.toNat? outs) (λ arr =>
            some (node, arr)
          )
        )
    | _ => none

def parse (input : String) : Option Graph :=
  let trimmed:= String.Slice.toString (String.trimAscii input)
  let lines := String.splitOn trimmed "\n"

  let edges : Std.HashMap Nat (Std.HashSet Nat) := {}
  let nodes : Std.HashSet Nat := {}

  (List.foldlM (λ (es, ns) line =>
    match parse_line line with
    | none => none
    | some (n, outs) =>
        let ns' := Std.HashSet.insert ns n
        some (Array.foldl (λ (es', ns'') out =>
          let new_ns := Std.HashSet.insert ns'' out
          let old_es_n := Std.HashMap.getD es' n {}
          let old_es_out := Std.HashMap.getD es' out {}
          let new_es := Std.HashMap.insertMany es' [
            (n, Std.HashSet.insert old_es_n out),
            (out, Std.HashSet.insert old_es_out n)
          ]
          (new_es, new_ns)
        ) (es, ns') outs)
  ) (edges, nodes)) lines

def part1 (input : String) : Nat :=
  match parse input with
  | none => 0
  | some g =>
    let start := get_corners g
    let order := bfs g start
    match Array.back? order with
    | none => 0
    | some n => n

abbrev Array2 := Array (Array Nat)

def get_graph_size (g : Graph) : Nat :=
  let nodes_3_edges := Std.HashMap.fold (λ acc v edges =>
    if Std.HashSet.size edges == 3 then
      List.cons v acc
    else
      acc
  ) [] g.1
  (List.length nodes_3_edges) / 4

def walk_along_edge (g : Graph) (start : Nat) (visited : Std.HashMap Nat Nat) : Option Nat :=
  let neighbors? := Std.HashMap.get? g.1 start
  Option.bind neighbors? (λ neighbors =>
    let non_visited_neighbors := Std.HashSet.toArray (Std.HashSet.filter (λ neighbor =>
      let neighbor_neighbors := Std.HashMap.getD g.1 neighbor {}
      !(Std.HashMap.contains visited neighbor) && (Std.HashSet.size neighbor_neighbors < 4)
    ) neighbors)
    match non_visited_neighbors with
    | #[e] => some e
    | _ => none
  )

def is_corner_node (g : Graph) (n : Nat) : Bool :=
  let neighbors := Std.HashMap.getD g.1 n {}
  Std.HashSet.size neighbors == 2

def get_one_edge_ind (g : Graph) (edge : Array Nat) (coords : Std.HashMap Nat Nat) : Nat → (Array Nat × Std.HashMap Nat Nat)
  | 0 => (edge, coords)
  | i + 1 =>
      let start? := Array.back? edge
      match start? with
      | none => (#[], {})
      | some start =>
          let next? := walk_along_edge g start coords
          match next? with
          | none => (edge, coords)
          | some n =>
              let new_edge := Array.push edge n
              let new_coords := Std.HashMap.insert coords n (Array.size edge)
              if is_corner_node g n then
                (new_edge, new_coords)
              else
                get_one_edge_ind g new_edge new_coords i

def get_one_edge (g : Graph) (start : Nat) : Array Nat × Std.HashMap Nat Nat :=
  match (Std.HashMap.getD g.1 start {}).toList with
  | [] => (#[start], Std.HashMap.ofList [(start, 0)])
  | first :: _ =>
      get_one_edge_ind g #[start, first] (Std.HashMap.ofList [(start, 0), (first, 1)]) ((get_graph_size g) + 1)

def walk_graph_from_edge (g : Graph) (start : Nat) (visited : Std.HashMap Nat Coord) : Option Nat :=
  let neighbors? := Std.HashMap.get? g.1 start
  Option.bind neighbors? (λ neighbors =>
    let non_visited_neighbors := Std.HashSet.toArray (Std.HashSet.filter (λ neighbor => !(Std.HashMap.contains visited neighbor)) neighbors)
    match non_visited_neighbors with
    | #[e] => some e
    | _ => none
  )

def has_corner_node (g : Graph) (row : Array Nat) : Bool :=
  Array.any row (λ n => is_corner_node g n)

def get_grid_from_edge_ind (g : Graph) (arr : Array2) (coords : Std.HashMap Nat Coord) : Nat → (Array2 × Std.HashMap Nat Coord)
  | 0 => (arr, coords)
  | i + 1 =>
      let start? := Array.back? arr
      match start? with
      | none => (#[], {})
      | some start =>
        let next? := Array.mapM (λ n => walk_graph_from_edge g n coords) start
        match next? with
        | none => (arr, coords)
        | some row =>
            let new_arr := Array.push arr row
            let new_coords := Array.foldl (λ acc (n, idx) => Std.HashMap.insert acc n (idx, Array.size arr)) coords (Array.zipIdx row)
            if has_corner_node g row then
              (new_arr, new_coords)
            else
              get_grid_from_edge_ind g new_arr new_coords i

def get_grid (g : Graph) : Array2 × Std.HashMap Nat Coord :=
  let corners := get_corners g
  match corners with
  | [] => (#[], {})
  | start :: _ =>
      let (edge, edge_coords) := get_one_edge g start
      let coords := Std.HashMap.map (λ _ v => (v, 0)) edge_coords
      get_grid_from_edge_ind g #[edge] coords ((get_graph_size g) + 1)

def symmetries : List (CoordI → CoordI) := [
  λ (x, y) => (x, y),
  λ (x, y) => (x, -y),
  λ (x, y) => (-x, y),
  λ (x, y) => (-x, -y),
  λ (x, y) => (y, x),
  λ (x, y) => (y, -x),
  λ (x, y) => (-y, x),
  λ (x, y) => (-y, -x),
]

def Coord.to_int (c : Coord) : CoordI := (c.1, c.2)

def orient (positions : Std.HashMap Nat Coord) (anchors : Std.HashMap Nat Coord) : Option (CoordI → CoordI) :=
  let anchor_list := Std.HashMap.toList anchors
  match anchor_list with
  | [] => none
  | (a1, c1) :: _ =>
      match positions[a1]? with
      | none => none
      | some p1 =>
          List.findSome? (λ symm =>
            let (sx, sy) := symm (Coord.to_int p1)
            let place := λ (q : CoordI) =>
              let (u, v) := symm q
              (u + ((c1.1 : Int) - sx), v + ((c1.2 : Int) - sy))
            let fits := List.all (anchor_list) (λ (a, c) =>
              Option.map (λ p => place (Coord.to_int p)) positions[a]? == some (Coord.to_int c)
            )
            if fits then
              some place
            else
              none
          ) symmetries

def part2 (input : String) (anchors : Std.HashMap Nat Coord) (target : Nat) : Coord :=
  match parse input with
  | none => (0, 0)
  | some g =>
      let (_, positions) := get_grid g
      match orient positions anchors, positions[target]? with
      | some place, some p =>
          let (x, y) := place (Coord.to_int p)
          (x.toNat, y.toNat)
      | _, _ => (0, 0)

def sample1 := "7-8
6-9,8
1-4,6
5-7,6,2
9-2,4
3-1
8-3"

def real_anchors : Std.HashMap Nat Coord := Std.HashMap.ofList [
  (1, (47, 30)),
  (2, (29, 59)),
  (3, (56, 35))
]

def sample_anchors : Std.HashMap Nat Coord := Std.HashMap.ofList [
  (1, (11, 20)),
  (2, (10, 22)),
  (3, (12, 20))
]

def puzzle : Puzzle where
  day := 6
  part1 := Part.simple part1 [(sample1, 6)]
  part2 := Part.custom
    (λ ((s, anchors, target) : String × Std.HashMap Nat Coord × Nat) => part2 s anchors target)
    (λ s => (s, real_anchors, 2026))
    [((sample1, sample_anchors, 7), (12, 22))]

end Day06
