import Std.Data.HashMap

import Aoc

namespace Day02

def path_order : Std.HashMap Char Nat := Std.HashMap.ofList [
  ('r', 5),
  ('o', 0),
  ('y', 1),
  ('g', 2),
  ('b', 3),
  ('v', 4),
]

abbrev PathNode := Subtype (λ c : Char => c ∈ path_order)
def PathNode.start : PathNode := Subtype.mk 'r' (by simp [path_order])

def get_distance (s : PathNode) (e : PathNode) : Nat :=
  let i := path_order[s.val]'s.property
  let j := path_order[e.val]'e.property
  (j + 6 - (i + 1)) % 6 + 1

def PathNode.parse? (c : Char) : Option PathNode :=
  if h : c ∈ path_order then
    some (Subtype.mk c h)
  else
    none

def parse? (input : String) : Option (List PathNode) :=
  let trimmed := String.Slice.toString (String.trimAscii input)
  List.mapM PathNode.parse? (String.toList trimmed)

def get_slice (l : List α) (s e : Nat) : List α :=
  List.take (e - s) (List.drop s l)

def part1 (input : String) : Nat :=
  let parsed? := parse? input

  match parsed? with
  | none => 0
  | some parsed =>
      let chars := List.cons PathNode.start parsed

      let zipped := List.zip (get_slice chars 0 (List.length chars - 1)) (get_slice chars 1 (List.length chars))

      (List.foldl (λ acc e => acc + (get_distance e.1 e.2)) 0) zipped

def get_max_idx (l : List Nat) : Option Nat :=
  Option.bind (List.max? l) (λ e => List.findIdx (λ x => e == x) l)

def get_next_worst (on : PathNode) (opts : List PathNode) : Option PathNode :=
  let dists : List Nat := List.map (λ c => get_distance on c) opts
  let max? : Option Nat := get_max_idx dists
  Option.bind max? (λ n => opts[n]?)

theorem get_next_worst_mem {on : PathNode} {opts : List PathNode} {x : PathNode}
    (h : get_next_worst on opts = some x) : x ∈ opts := by
  unfold get_next_worst at h
  cases hm : get_max_idx (List.map (λ c => get_distance on c) opts) with
  | none => simp [hm] at h
  | some n =>
      simp [hm, Option.bind_some] at h
      exact List.mem_of_getElem? h

def arrange : Nat → PathNode → List PathNode → List PathNode
  | 0, _, _ => []
  | n + 1, c, remaining =>
    let next := get_next_worst c remaining
    match next with
    | none => []
    | some next => next :: arrange n next (List.erase remaining next)

theorem arrange_mem : ∀ (n : Nat) (c : PathNode) (l : List PathNode) (x : PathNode),
    x ∈ arrange n c l → x ∈ l
  | 0, _, _, _, h => by simp [arrange] at h
  | n + 1, c, l, x, h => by
    cases hm : get_next_worst c l with
    | none => simp [arrange, hm] at h
    | some p =>
      have hp : p ∈ l := get_next_worst_mem hm
      simp [arrange, hm] at h
      cases h with
      | inl h => rw [h]; exact hp
      | inr h => exact List.mem_of_mem_erase (arrange_mem n p _ x h)

def count_occurrences (l : List PathNode) : Std.HashMap PathNode Nat :=
  (List.foldl (λ acc e => Std.HashMap.alter acc e (
    λ v? =>
      match v? with
      | none => some 1
      | some v => some (v + 1)
  )) {}) l

def part2 (input : String) : Nat :=
  let parsed? := parse? input

  match parsed? with
  | none => 0
  | some parsed =>
      let counts := (count_occurrences parsed)
      let keys := Std.HashMap.keys counts
      let key_order := arrange (List.length keys) PathNode.start keys

      let worst_str := (List.foldl (λ acc (k : {x // x ∈ key_order}) =>
        let hk : k.val ∈ counts :=
          Std.HashMap.mem_keys.mp (arrange_mem _ _ _ _ k.property)
        acc ++ (String.ofList (List.replicate (counts[k.val]'hk) k.val))) "") key_order.attach

      part1 worst_str

def sample1 := "roygbv"
def sample2 := "vbgyor"
def sample3 := "vvvvvv"

def sample4 := "vrvbvg"
def sample5 := "groovyyoyo"
def sample6 := "roygbvroygbvroygbv"

def puzzle : Puzzle where
  day := 2
  part1 := toString ∘ part1
  part2 := toString ∘ part2
  tests1 := [(sample1, Nat.repr 11), (sample2, Nat.repr 30), (sample3, Nat.repr 35)]
  tests2 := [(sample4, Nat.repr 33), (sample5, Nat.repr 55), (sample6, Nat.repr 103)]

end Day02
