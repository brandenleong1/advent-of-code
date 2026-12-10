import Std.Data.HashSet

import Aoc
import puzzles.Utils

namespace Day03

section
variable {rows cols : Nat}

def check_rect (g : Utils.Grid2' Bool rows cols) (p1 : Utils.Coord) (p2 : Utils.Coord) : Option Bool :=
  match (Utils.Grid2'.pos? p1 : Option (Utils.Grid2'.Pos rows cols)), (Utils.Grid2'.pos? p2 : Option (Utils.Grid2'.Pos rows cols)) with
  | some (r1, c1), some (r2, c2) =>
      some (Utils.Grid2'.get g (r1, c1) && Utils.Grid2'.get g (r2, c2) &&
            Utils.Grid2'.get g (r1, c2) && Utils.Grid2'.get g (r2, c1))
  | _, _ => none

def get_points (g : Utils.Grid2' Bool rows cols) : Array Utils.Coord :=
  Utils.Grid2'.fold g (λ acc (r, c) e => if e then Array.push acc (r.val, c.val) else acc) #[]

end

def parse (input : String) : Utils.Array2 Bool :=
  let trimmed := String.Slice.toString (String.trimAscii input)
  let lines := List.toArray (String.splitOn trimmed "\n")
  let grid_chars := Array.map (λ line => (Utils.str_to_arr line)) lines

  Array.map (λ r => (Array.map (λ c => c == '#') r)) grid_chars

def part1 (input : String) : Nat :=
  match Utils.Array2.toGrid2 (parse input) with
  | none => 0
  | some grid2 =>
    let r_max := grid2.height
    let c_max := grid2.width
    Utils.Grid2'.fold grid2.grid (λ acc (r, c) _ =>
      let r_i := r.val
      let c_i := c.val

      if r_i < r_max - 1 then
        if c_i < c_max - 1 then
          let d_to_go := Nat.min (r_max - r_i - 1) (c_max - c_i - 1)

          let search_rs := Array.range' (r_i + 1) d_to_go 1

          (Array.foldl (λ acc_r2 r2 =>
            let c2 := c_i + (r2 - r_i)
            match check_rect grid2.grid (r_i, c_i) (r2, c2) with
            | none => acc_r2
            | some b => acc_r2 + (Bool.toNat b)
          ) acc) search_rs
        else
          acc
      else
        acc
    ) 0

def part2 (input : String) : Nat :=
  match Utils.Array2.toGrid2 (parse input) with
  | none => 0
  | some grid2 =>
    let points := get_points grid2.grid
    let points_set := Std.HashSet.ofArray points

    (Array.foldl (λ acc1 p1 =>
      (Array.foldl (λ acc2 p2 =>
        let (r1, c1) := p1
        let (r2, c2) := p2
        if r2 ≥ r1 && c2 > c1 then
          let dx := r2 - r1
          let dy := c2 - c1
          if dx ≤ c1 && Std.HashSet.contains points_set (r1 + dy, c1 - dx) && Std.HashSet.contains points_set (r2 + dy, c2 - dx) then
            acc2 + 1
          else
            acc2
        else
          acc2
      ) acc1) points
    ) 0) points

def sample1 := "#...#
.....
.....
.....
#...#"

def sample2 := ".#..#
.....
.....
.#..#
....."

def sample3 := ".....
.....
.##..
.##..
....."

def sample4 := "#.###
.##.#
##.##
.#.#.
.##.#"

def sample5 := "#..#
.##.
.##.
#..#"

def sample6 := "#...#
.....
..#.#
.....
#.#.#"

def sample7 := "#...#..
.......
..#...#
.......
#...#..
.......
..#...#"

def sample8 := ".##..
.##.#
.....
#.##.
..##."

def sample9 := "#.#.#
.....
#.#.#
.....
#.#.#"

def sample10 := "#####
#####
#####
#####
#####"

def sample11 := "#...#
.....
.....
.....
#...#"

def sample12 := ".#...
....#
.....
#....
...#."

def sample13 := "..#..
.....
#...#
.....
..#.."

def sample14 := "....#..
.......
#......
.......
......#
.......
..#...."

def sample15 := "#..#..#
.......
.......
#..#..#
.......
.......
#..#..#"

def sample16 := "..#....
....#..
.#....#
...#...
#....#.
..#....
....#.."

def sample17 := "#.###
.##.#
##.##
.#.#.
.##.#"

def sample18 := "#######
#######
#######
#######
#######
#######
#######"

def puzzle : Puzzle where
  day := 3
  part1 := Part.simple part1 [
    (sample1, 1),
    (sample2, 1),
    (sample3, 1),
    (sample4, 1),
    (sample5, 2),
    (sample6, 2),
    (sample7, 2),
    (sample8, 2),
    (sample9, 5),
    (sample10, 30)
  ]
  part2 := Part.simple part2 [
    (sample11, 1),
    (sample12, 1),
    (sample13, 1),
    (sample14, 1),
    (sample15, 6),
    (sample16, 6),
    (sample17, 5),
    (sample18, 196)
  ]

end Day03
