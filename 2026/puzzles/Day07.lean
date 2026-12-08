import Std.Data.HashMap
import Std.Data.HashSet

import Aoc

namespace Day07

abbrev Coord := Int × Int
abbrev NameReg := Std.HashMap String Nat

structure LinEq where
  coefficients : Std.HashMap Nat Rat
  rhs : Rat

def LinEq.sub_scaled (r0 : LinEq) (r1 : LinEq) (f : Rat) : LinEq :=
  -- r0 - f * r1
  let coeff' := Std.HashMap.fold (λ acc r1_k r1_v =>
    let r0_v := Std.HashMap.getD acc r1_k 0
    let v' := r0_v - (f * r1_v)
    if v' == 0 then
      Std.HashMap.erase acc r1_k
    else
      Std.HashMap.insert acc r1_k v'
  ) r0.coefficients r1.coefficients
  let rhs' := r0.rhs - (f * r1.rhs)
  {coefficients := coeff', rhs := rhs'}

def LinEq.eliminate (r : LinEq) (system : Std.HashMap Nat LinEq) : LinEq :=
  Std.HashMap.fold (λ acc k _ =>
    match system[k]? with
    | some r2 => LinEq.sub_scaled acc r2 (Std.HashMap.getD acc.coefficients k 0)
    | _ => acc
  ) r r.coefficients

def add_eq (system : Std.HashMap Nat LinEq) (r : LinEq) : Std.HashMap Nat LinEq :=
  let eliminated := LinEq.eliminate r system
  match Std.HashMap.toList eliminated.coefficients with
  | [] => system
  | (next, coeff) :: _ =>
      let normalized : LinEq := {
        coefficients := Std.HashMap.map (λ _ v => v / coeff) eliminated.coefficients,
        rhs := eliminated.rhs / coeff
      }
      let system' := Std.HashMap.map (λ _ row =>
        match row.coefficients[next]? with
        | some g => LinEq.sub_scaled row normalized g
        | none => row
      ) system
      Std.HashMap.insert system' next normalized

def parse_int (s : String) : Option Int :=
  if String.startsWith s "+" then
    String.Slice.toInt? (String.drop s 1)
  else
    String.toInt? s

def parse_pos (s : String) : Option Coord :=
  let args := String.splitOn s ","
  match args with
  | [x, y] => Option.bind (parse_int x) (λ c1 => Option.bind (parse_int y) (λ c2 => (c1, c2)))
  | _ => none

def NameReg.insert (name : String) (reg : NameReg) : Nat × NameReg :=
  match reg[name]? with
  | some id => (id, reg)
  | none =>
      let id := Std.HashMap.size reg
      (id, Std.HashMap.insert reg name id)

def LinEq.parse_command (input : String) (reg : NameReg) : Option (NameReg × LinEq × LinEq) :=
  if String.contains input " is at " then
    let args := String.splitOn input " is at "
    match args with
    | [x, pos] => Option.bind (parse_pos pos) (λ p =>
        let (id, reg') := NameReg.insert x reg
        let eq1 : LinEq := {coefficients := Std.HashMap.ofList [(id, 1)], rhs := p.1}
        let eq2 : LinEq := {coefficients := Std.HashMap.ofList [(id, 1)], rhs := p.2}
        (reg', eq1, eq2)
      )
    | _ => none
  else if String.contains input " is between " then
    let args := String.splitOn input " is between "
    match args with
    | [x, cs] =>
        let ps := String.splitOn cs " and "
        match ps with
        | [a, b] =>
          let (id_x, reg') := NameReg.insert x reg
          let (id_a, reg'') := NameReg.insert a reg'
          let (id_b, reg''') := NameReg.insert b reg''
          let eq1 : LinEq := {coefficients := Std.HashMap.ofList [(id_x, -2), (id_a, 1), (id_b, 1)], rhs := 0}
          let eq2 : LinEq := {coefficients := Std.HashMap.ofList [(id_x, -2), (id_a, 1), (id_b, 1)], rhs := 0}
          (reg''', eq1, eq2)
        | _ => none
    | _ => none
  else
    let args := String.splitOn input " is "
    match args with
    | [x, relative] =>
        let ps := String.splitOn relative " from "
        match ps with
        | [d, c] => Option.bind (parse_pos d) (λ p =>
            let (id_x, reg') := NameReg.insert x reg
            let (id_c, reg'') := NameReg.insert c reg'
            let eq1 : LinEq := {coefficients := Std.HashMap.ofList [(id_x, 1), (id_c, -1)], rhs := p.1}
            let eq2 : LinEq := {coefficients := Std.HashMap.ofList [(id_x, 1), (id_c, -1)], rhs := p.2}
            (reg'', eq1, eq2)
          )
        | _ => none
    | _ => none

def get_solved_val (system : Std.HashMap Nat LinEq) (id : Nat) : Option Rat :=
  match system[id]? with
  | some row =>
      if Std.HashMap.size row.coefficients == 1 then
        some row.rhs
      else
        none
  | none => none

def locate (reg : NameReg) (xs : List LinEq) (ys : List LinEq) (name : String) : Option Coord :=
  match reg[name]? with
  | none => none
  | some id =>
      let sx := List.foldl add_eq {} xs
      let sy := List.foldl add_eq {} ys
      match get_solved_val sx id, get_solved_val sy id with
      | some x, some y => some (x.floor, y.floor)
      | _, _ => none

def parse (input : String) : Option (NameReg × List LinEq × List LinEq) :=
  let trimmed := String.Slice.toString (String.trimAscii input)
  let commands := String.splitOn trimmed "\n"

  List.foldlM (λ (reg, xs, ys) command =>
    Option.map (λ (reg', ex, ey) => (reg', ex :: xs, ey :: ys)) (LinEq.parse_command command reg)
  ) ({}, [], []) commands

def part1 (input : String) : Coord :=
  let parsed? := parse input
  match parsed? with
  | none => (0, 0)
  | some (reg, xs, ys) =>
      match locate reg xs ys "SHOVEL" with
      | none => (0, 0)
      | some c => c

def part2 (input : String) : Coord :=
  let parsed? := parse input
  match parsed? with
  | none => (0, 0)
  | some (reg, xs, ys) =>
      match locate reg xs ys "X" with
      | none => (0, 0)
      | some c => c

def sample1 := "A is at 10606,13707
B is +17,-161 from A
C is -91,+60 from D
E is at 10379,13888
G is +0,-0 from H
SHOVEL is between F and C
F is at 9960,13817
D is between E and B"

def puzzle : Puzzle where
  day := 7
  part1 := Part.simple part1 [(sample1, (10185, 13797))]
  part2 := Part.simple part2 []

end Day07
