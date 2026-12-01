import Aoc
-- import puzzles.Day01

def puzzles : List Puzzle := [
  -- Day01.puzzle,
]

def pad (n : Nat) : String :=
  if n < 10 then s!"0{n}" else toString n

/-- Prints the results of one part's tests; returns whether they all passed. -/
def check (label : String) (solve : String → String) (tests : List (String × String)) : IO Bool := do
  let failures := tests.filterMap fun (input, expected) =>
    let got := solve input
    if got == expected then none else some s!"expected {expected}, got {got}"
  if tests.isEmpty then
    IO.println s!"  {label}: no tests"
  else if failures.isEmpty then
    IO.println s!"  {label}: {tests.length} passed"
  else
    for f in failures do
      IO.println s!"  {label}: FAIL {f}"
  return failures.isEmpty

def solve (p : Puzzle) : IO Unit := do
  let path := s!"inputs/day{pad p.day}.txt"
  if ← System.FilePath.pathExists path then
    let input ← IO.FS.readFile path
    IO.println s!"  answer 1: {p.part1 input}"
    IO.println s!"  answer 2: {p.part2 input}"
  else
    IO.println s!"  no {path}"

/-- `aoc` tests every day; `aoc <day>` tests that day, then solves its real input. -/
def main (args : List String) : IO UInt32 := do
  let selected := match args.head? >>= String.toNat? with
    | some day => puzzles.filter (Puzzle.day · == day)
    | none => puzzles
  if selected.isEmpty then
    IO.eprintln "no matching puzzles registered in Main.lean"
    return 1
  let mut allPassed := true
  for p in selected do
    IO.println s!"Day {pad p.day}"
    let ok1 ← check "part 1" p.part1 p.tests1
    let ok2 ← check "part 2" p.part2 p.tests2
    allPassed := allPassed && ok1 && ok2
    if !args.isEmpty then
      solve p
  return if allPassed then 0 else 1
