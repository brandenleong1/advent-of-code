import Aoc
import puzzles.Utils

namespace Day08

def triangle (n : Nat) : Nat := n * (n + 1) / 2

def calculate_num_steps (starting_len : Nat) (target_len : Nat) : Nat :=
  let grow_by := target_len - starting_len
  let n := ((Nat.sqrt (grow_by * 8 + 1)) - 1) / 2
  if triangle n < grow_by then
    n + 1
  else
    n

def get_char_at (seed : Array Char) (idx : Nat) : Nat → Option Char
  | 0 => none
  | i + 1 =>
      let n := Array.size seed
      if idx < n then
        seed[idx]?
      else
        let k := calculate_num_steps n (idx + 1)
        let block_start := n + triangle (k - 1)
        let j := idx - block_start
        get_char_at seed (2 * k - 2 - j) i

def parse (input : String) : Option (String × Nat × Nat) :=
  let trimmed := String.Slice.toString (String.trimAscii input)
  let lines := List.map (λ line => String.splitOn line ": ") (String.splitOn trimmed "\n")

  match lines with
  | [[_, seed], [_, pw_start?], [_, pw_length?]] =>
      Option.bind (String.toNat? pw_start?) (λ pw_start =>
        (Option.bind (String.toNat? pw_length?) (λ pw_length =>
          (seed, pw_start, pw_length)
        ))
      )
  | _ => none

def part1 (input : String) : String :=
  let parsed? := parse input

  match parsed? with
  | none => ""
  | some (seed, pw_start, pw_length) =>
      let letters := List.filterMap (λ i => get_char_at (Utils.str_to_arr seed) i (i + 1)) (List.range' (pw_start - 1) pw_length)
      String.ofList letters

def part2 (input : String) : String :=
  let parsed? := parse input

  let pw_start_offset := 100000000000000

  match parsed? with
  | none => ""
  | some (seed, pw_start, pw_length) =>
      let pw_start' := pw_start + pw_start_offset
      let letters := List.filterMap (λ i => get_char_at (Utils.str_to_arr seed) i (i + 1)) (List.range' (pw_start' - 1) pw_length)
      String.ofList letters

def sample1 := "Seed: abcde
Password start: 60
Password length: 8"

def puzzle : Puzzle where
  day := 8
  part1 := Part.simple part1 [(sample1, "dceacbed")]
  part2 := Part.simple part2 [(sample1, "edebcaac")]

end Day08
