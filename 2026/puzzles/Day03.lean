import Std.Data.HashSet

import Aoc
import puzzles.Utils

namespace Day03

abbrev Array2 := Array (Array Bool)
abbrev Coord := Nat × Nat

structure Grid2 where
  grid : Array2
  width: Nat
  p: ∀ r : Fin (Array.size grid), (Array.size grid[r]) = width

def Array2.toGrid2 (a : Array2) : Option Grid2 :=
  let width := Option.getD (Option.map Array.size a[0]?) 0
  if h : ∀ r : Fin (Array.size a), (Array.size a[r]) = width then
    some { grid := a, width := width, p := h }
  else
    none

abbrev Grid2.Pos (g : Grid2) := Fin (Array.size g.grid) × Fin g.width

def Grid2.pos? (g : Grid2) (c : Coord) : Option (Grid2.Pos g) :=
  if hr : c.1 < Array.size g.grid then
    if hc : c.2 < g.width then
      some (Fin.mk c.1 hr, Fin.mk c.2 hc)
    else
      none
  else
    none

def Grid2.get (g : Grid2) (r : Fin (Array.size g.grid)) (c : Fin g.width) : Bool :=
  g.grid[r][c]'(by have := g.p r; omega)

def check_rect (g : Grid2) (p1 : Coord) (p2 : Coord) : Option Bool :=
  match (Grid2.pos? g p1), (Grid2.pos? g p2) with
  | some (r1, c1), some (r2, c2) =>
      some (Grid2.get g r1 c1 && Grid2.get g r2 c2 && Grid2.get g r1 c2 && Grid2.get g r2 c1)
  | _, _ => none

def parse (input : String) : Array2 :=
  let trimmed := String.Slice.toString (String.trimAscii input)
  let lines := List.toArray (String.splitOn trimmed "\n")
  let grid_chars := Array.map (λ line => (Utils.str_to_arr line)) lines

  Array.map (λ r => (Array.map (λ c => c == '#') r)) grid_chars

def part1 (input : String) : Nat :=
  let a : Array2 := parse input
  let g? := Array2.toGrid2 a

  match g? with
  | none => 0
  | some g =>
    (Array.foldl (λ acc_r r =>
      (Array.foldl (λ acc_c c =>
        let r_i := r.2
        let c_i := c.2

        let coord : Coord := (r_i, c_i)

        let r_max := Array.size g.grid
        let c_max := g.width

        if r_i < r_max - 1 then
          if c_i < c_max - 1 then
            let d_to_go := Nat.min (r_max - r_i - 1) (c_max - c_i - 1)

            let search_rs := Array.range' (r_i + 1) d_to_go 1

            (Array.foldl (λ acc_r2 r2 =>
              let c2 := c_i + (r2 - r_i)
              let res := check_rect g coord (r2, c2)
                match res with
                | none => acc_r2
                | some b =>
                  acc_r2 + (Bool.toNat b)
            ) acc_c) search_rs

          else
            acc_c
        else
          acc_c
      ) acc_r) (Array.zipIdx r.1)
    ) 0) (Array.zipIdx g.grid)

def get_points (g : Array2) : Array Coord :=
  Array.flatMap (λ (r, r_i)  =>
    Array.filterMap (λ (e, c_i) =>
      if e then
        some (r_i, c_i)
      else
        none
    ) (Array.zipIdx r)
  ) (Array.zipIdx g)

def part2 (input : String) : Nat :=
  let a : Array2 := parse input
  let g? := Array2.toGrid2 a

  match g? with
  | none => 0
  | some g =>
    let points := get_points g.grid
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
  part1 := toString ∘ part1
  part2 := toString ∘ part2
  tests1 := [
    (sample1, Nat.repr 1),
    (sample2, Nat.repr 1),
    (sample3, Nat.repr 1),
    (sample4, Nat.repr 1),
    (sample5, Nat.repr 2),
    (sample6, Nat.repr 2),
    (sample7, Nat.repr 2),
    (sample8, Nat.repr 2),
    (sample9, Nat.repr 5),
    (sample10, Nat.repr 30)
  ]
  tests2 := [
    (sample11, Nat.repr 1),
    (sample12, Nat.repr 1),
    (sample13, Nat.repr 1),
    (sample14, Nat.repr 1),
    (sample15, Nat.repr 6),
    (sample16, Nat.repr 6),
    (sample17, Nat.repr 5),
    (sample18, Nat.repr 196)
  ]

end Day03
