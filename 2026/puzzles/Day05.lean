import Std.Data.HashMap

import Aoc

namespace Day05

inductive Key where
  | A (a : Nat)
  | mulA (a : Nat)
  | divA (a : Nat)
  | AtoB (a : Nat) (B : Nat)
  | oct
  | bksp
  deriving Repr

abbrev Display (digits : Nat) := Fin (10 ^ digits)

def Key.apply_no_limit (n : Nat) (k : Key) : Nat :=
  match k with
  | Key.A a => n * 10 + a
  | Key.mulA a => n * a
  | Key.divA a => n / a
  | Key.AtoB a b =>
      let s := String.replace (Nat.repr n) (Nat.repr a) (Nat.repr b)
      match String.toNat? s with
      | none => 0
      | some p => p
  | Key.oct =>
      match String.toNat? (String.ofList (Nat.toDigits 8 n)) with
      | none => 0
      | some p => p
  | Key.bksp => n / 10

def Key.apply {limit : Nat} (n : Fin limit) (k : Key) : Fin limit :=
  let raw := Key.apply_no_limit n.val k
  if h : raw < limit then
    Fin.mk raw h
  else
    n

theorem size_le {N : Nat} {β : Type} (m : Std.HashMap (Fin N) β) : m.size ≤ N := by
  have sub : Std.HashMap.keys m ⊆ List.finRange N := λ x _ => List.mem_finRange x
  have := List.Nodup.length_le_of_subset (Std.HashMap.nodup_keys (m := m)) sub
  grind

def bfs_press_every_key_once {α : Type} [BEq α] [Hashable α] (step : α → Key → α) (keys : Array Key) (depth : Nat) (frontier : Array α) (visited : Std.HashMap α Nat) : Array α × Std.HashMap α Nat :=
  Array.foldl (λ acc_n n =>
    Array.foldl (λ acc_k k =>
      let (next_frontier, visited) := acc_k
      let new_n := step n k
      if Std.HashMap.contains visited new_n then
        acc_k
      else
        (Array.push next_frontier new_n, Std.HashMap.insert visited new_n (depth + 1))
    ) acc_n keys
  ) (#[], visited) frontier

def bfs_keys (keys : Array Key) : Nat → Nat → Array Nat → Std.HashMap Nat Nat → Std.HashMap Nat Nat
  | 0, _, _, visited => visited
  | presses + 1, depth, frontier, visited =>
    let (next_frontier, next_visited) := bfs_press_every_key_once Key.apply_no_limit keys depth frontier visited
    bfs_keys keys presses (depth + 1) next_frontier next_visited

def bfs_keys_no_press_limit {N : Nat} (keys : Array Key) (depth : Nat) (frontier : Array (Fin N)) (visited : Std.HashMap (Fin N) Nat) : Std.HashMap (Fin N) Nat :=
  let (next_frontier, next_visited) := bfs_press_every_key_once Key.apply keys depth frontier visited
  if h : Std.HashMap.size visited < Std.HashMap.size next_visited then
    bfs_keys_no_press_limit keys (depth + 1) next_frontier next_visited
  else
    next_visited
termination_by N - (Std.HashMap.size visited)
decreasing_by
  have bounded := size_le next_visited
  omega

def strip_brackets? (s : String) : Option String.Slice :=
  if String.startsWith s "[" && String.endsWith s "]" then
    some (String.Slice.dropEnd (String.drop s 1) 1)
  else
    none

def parse_key (input : String) : Option Key :=
  match strip_brackets? input with
  | none => none
  | some s =>
    if s == String.toSlice "oct" then
      some Key.oct
    else if s == String.toSlice "bksp" then
      some Key.bksp
    else if String.Slice.startsWith s "*" then
      let n := String.Slice.drop s 1
      Option.bind (String.Slice.toNat? n) (λ a => Key.mulA a)
    else if String.Slice.startsWith s "/" then
      let n := String.Slice.drop s 1
      Option.bind (String.Slice.toNat? n) (λ a => Key.divA a)
    else if String.Slice.contains s "->" then
      let args := String.splitOn (String.Slice.toString s) "->"
      match args with
      | [n, m] =>
          Option.bind (String.toNat? n) (λ a => (Option.bind (String.toNat? m) (λ b => Key.AtoB a b)))
      | _ => none
    else
      Option.bind (String.Slice.toNat? s) (λ a => Key.A a)

def parse (input : String) : Option (Array Key) :=
  let trimmed := String.Slice.toString (String.trimAscii input)
  let keys := List.toArray (String.splitOn trimmed " ")

  Array.mapM parse_key keys

def part1 (input : String) : Nat :=
  let parsed := parse input

  match parsed with
  | none => 0
  | some keys =>
      let visited := bfs_keys keys 3 0 #[0] (Std.HashMap.ofList [(0, 0)])
      Std.HashMap.fold (λ acc k _ => acc + k) 0 visited

def part2 (input : String) : Nat :=
  let parsed := parse input

  match parsed with
  | none => 0
  | some keys =>
      let start : Display 4 := Fin.mk 0 (Nat.pow_pos (by decide))
      let visited := bfs_keys_no_press_limit keys 0 #[start] (Std.HashMap.ofList [(start, 0)])
      Std.HashMap.fold (λ acc k _ => acc + k.val) 0 visited

def sample1 := "[9] [*9] [/2] [1->9] [oct] [bksp]"

def puzzle : Puzzle where
  day := 5
  part1 := toString ∘ part1
  part2 := toString ∘ part2
  tests1 := [(sample1, Nat.repr 4268)]
  tests2 := [(sample1, Nat.repr 35332647)]

end Day05
