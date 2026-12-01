/-- One day's solution plus the examples from the puzzle text. -/
structure Puzzle where
  day : Nat
  part1 : String → String
  part2 : String → String
  /-- `(example input, expected answer)` pairs. -/
  tests1 : List (String × String) := []
  tests2 : List (String × String) := []
