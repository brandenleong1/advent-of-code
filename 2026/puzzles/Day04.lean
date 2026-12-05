import Std.Data.HashSet

import Aoc
import puzzles.Utils

namespace Day04

def test_len (code : Array Char) (n : Nat) : Bool :=
  let step (i : Nat) (h : i < Array.size code) (window : Array Char) : Option (Array Char) :=
    let c := code[i]'h
    if c == '?' then
      some window
    else
      match hm : window[i % n]? with
      | some '?' => some (Array.set window (i % n) c (by grind))
      | some x => if x == c then some window else none
      | none => none

  Option.isSome (Nat.foldM (Array.size code) step (Array.replicate n '?'))

def check_barcode (code : Array Char) : Nat :=
  match code with
  | #[] => 0
  | _ =>
      let ns := Array.range' 1 (Array.size code)
      Option.getD (Array.find? (λ n => test_len code n) ns) 0

def parse_one_line (input : String) : Array Char :=
  let trimmed := String.Slice.toString (String.trimAscii input)
  let line := String.join (String.splitOn trimmed "\n")

  Utils.str_to_arr line

def parse (input : String) : Array (Array Char) :=
  let trimmed := String.Slice.toString (String.trimAscii input)
  let lines := List.toArray (String.splitOn trimmed "\n")

  Array.map (λ line => Utils.str_to_arr line) lines

def part1 (input : String) : Nat :=
  let parsed := parse input

  Array.foldl (λ acc code => acc + (check_barcode code)) 0 parsed

def part2 (input : String) : Nat :=
  let parsed := parse_one_line input

  check_barcode parsed

def sample1 := "rgbrgbrgbr
?rv
o??v???y
??bg?v??
??b?????
???"

def sample2 := "rro??
?g
?g???
??r?????
??g?
??
yy?v?o
???v
b?g??
?y??v?or
????r?o
??
?????
?r??v?r"

def puzzle : Puzzle where
  day := 4
  part1 := toString ∘ part1
  part2 := toString ∘ part2
  tests1 := [(sample1, Nat.repr 16)]
  tests2 := [(sample2, Nat.repr 16)]

end Day04
