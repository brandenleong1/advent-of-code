import Aoc
import puzzles.Day01
import puzzles.Day02
import puzzles.Day03
import puzzles.Day04
import puzzles.Day05
import puzzles.Day06
import puzzles.Day07
import puzzles.Day08
import puzzles.Day09
import puzzles.Day10

def puzzles : List Puzzle := [
  Day01.puzzle,
  Day02.puzzle,
  Day03.puzzle,
  Day04.puzzle,
  Day05.puzzle,
  Day06.puzzle,
  Day07.puzzle,
  Day08.puzzle,
  Day09.puzzle,
  Day10.puzzle,
]

def pad (n : Nat) : String :=
  if n < 10 then s!"0{n}" else toString n

/-- Prints the results of one part's tests; returns whether they all passed. -/
def check (label : String) (p : Part) : IO Bool := do
  let failures := p.tests.filterMap fun (input, expected) =>
    let got := p.solve input
    if got == expected then none else some s!"expected {expected}, got {got}"
  if p.tests.isEmpty then
    IO.println s!"  {label}: no tests"
  else if failures.isEmpty then
    IO.println s!"  {label}: {p.tests.length} passed"
  else
    for f in failures do
      IO.println s!"  {label}: FAIL {f}"
  return failures.isEmpty

/-- Reads the real input from `file?` (`-` means stdin), defaulting to `inputs/dayNN.txt`. -/
def readInput (day : Nat) (file? : Option String) : IO (Option String) := do
  let path := file?.getD s!"inputs/day{pad day}.txt"
  if path == "-" then
    let stdin ← IO.getStdin
    if ← stdin.isTty then
      IO.eprintln "  paste input, then press Ctrl-D on an empty line:"
    return some (← stdin.readToEnd)
  if ← System.FilePath.pathExists path then
    return some (← IO.FS.readFile path)
  IO.println s!"  no {path}"
  return none

def solve (p : Puzzle) (file? : Option String) : IO Unit := do
  if let some input ← readInput p.day file? then
    IO.println s!"  answer 1: {p.part1.solve (p.part1.fromFile input)}"
    IO.println s!"  answer 2: {p.part2.solve (p.part2.fromFile input)}"

/--
`aoc` tests every day.
`aoc <day> [file | -]` tests that day, then solves the real input:
`inputs/dayNN.txt` by default, `file` if given, or stdin for `-`.
-/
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
    let ok1 ← check "part 1" p.part1
    let ok2 ← check "part 2" p.part2
    allPassed := allPassed && ok1 && ok2
    if !args.isEmpty then
      solve p args[1]?
  return if allPassed then 0 else 1
