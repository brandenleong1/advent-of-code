/-- One part of a day. `Input` and `Answer` can be any types. -/
structure Part where
  Input : Type
  Answer : Type
  [beq : BEq Answer]
  [toStr : ToString Answer]
  solve : Input → Answer
  /-- Builds the real input from the contents of the input file. -/
  fromFile : String → Input
  /-- `(example input, expected answer)` pairs. -/
  tests : List (Input × Answer)

instance (p : Part) : BEq p.Answer := p.beq
instance (p : Part) : ToString p.Answer := p.toStr

/-- The usual case: the input is the input file's contents. -/
def Part.simple {β : Type} [BEq β] [ToString β] (solve : String → β)
    (tests : List (String × β) := []) : Part :=
  { Input := String, Answer := β, solve := solve, fromFile := id, tests := tests }

/-- A part that needs more than the file. `solve` takes the input as a tuple,
    and `fromFile` builds that tuple for the real input. -/
def Part.custom {α β : Type} [BEq β] [ToString β] (solve : α → β) (fromFile : String → α)
    (tests : List (α × β) := []) : Part :=
  { Input := α, Answer := β, solve := solve, fromFile := fromFile, tests := tests }

/-- One day's solution plus the examples from the puzzle text. -/
structure Puzzle where
  day : Nat
  part1 : Part
  part2 : Part
