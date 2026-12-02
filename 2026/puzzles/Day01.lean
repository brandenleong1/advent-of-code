import Std.Data.HashMap

import Aoc

namespace Day01

abbrev Entry := Nat × Nat
abbrev OpEntry := Option Entry

def compare (f : Entry → Entry → Bool) (e : Entry) : OpEntry → Bool
  | none => true
  | some x => f e x

def update (f : Entry → Entry → Bool) (top : OpEntry × OpEntry × OpEntry) (e : Entry) : OpEntry × OpEntry × OpEntry :=
  let (a, b, c) := top
  if compare f e a then (e, a, b)
  else if compare f e b then (a, e, b)
  else if compare f e c then (a, b, e)
  else top

def get_nth_three_vals (counts : Std.HashMap Nat Nat) (f : Entry → Entry → Bool) : Array Nat :=
  let base : OpEntry × OpEntry × OpEntry := (none, none, none)
  let (a, b, c) := Std.HashMap.fold (λ top n count => update f top (n, count)) base counts
  List.toArray (List.filterMap (λ oe => Option.map (λ e => e.1) oe) [a, b, c])

def count (nums: List Nat) : Std.HashMap Nat Nat :=
  (List.foldl (λ acc e => Std.HashMap.insert acc e ((Std.HashMap.getD acc e 0) + 1)) {}) nums

def parse (input : String) : List Nat :=
  let trimmed := String.Slice.toString (String.trimAscii input)
  let nums := List.mapTR (λ s => String.toNat! s) (String.splitToList trimmed (λ c => c == '\n'))
  nums

def part1 (input : String) : Nat :=
  let nums : List Nat := parse input
  let f : Entry → Entry → Bool := λ e x => e.2 > x.2

  let totals := get_nth_three_vals (count nums) f

  totals.prod

def part2 (input : String) : Nat :=
  let nums : List Nat := parse input
  let f : Entry → Entry → Bool := λ e x => e.2 < x.2

  let totals := get_nth_three_vals (count nums) f

  totals.prod

def sample1 := "57
57
55
57
76
78
57
45
43
78
43
76
43
78
57
45
57
76
43
43
76"

def puzzle : Puzzle where
  day := 1
  part1 := toString ∘ part1
  part2 := toString ∘ part2
  tests1 := [(sample1, Nat.repr (76 * 57 * 43))]
  tests2 := [(sample1, Nat.repr (45 * 78 * 55))]

end Day01
