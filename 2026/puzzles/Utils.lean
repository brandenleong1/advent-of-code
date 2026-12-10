namespace Utils

def str_to_arr (s : String) : Array Char :=
  String.foldl (λ acc c => Array.push acc c) (Array.emptyWithCapacity (String.length s)) s

abbrev Array2 (α : Type) := Array (Array α)
abbrev Coord := Nat × Nat

abbrev Grid2' (α : Type) (h w : Nat) := Vector (Vector α w) h

abbrev Grid2'.Pos (h w : Nat) := Fin h × Fin w

section
variable {α : Type} {h w : Nat}

def Grid2'.get (g : Grid2' α h w) (p : Grid2'.Pos h w) : α :=
  g[p.1][p.2]

def Grid2'.set (g : Grid2' α h w) (p : Grid2'.Pos h w) (x : α) : Grid2' α h w :=
  Vector.set g p.1 (Vector.set g[p.1] p.2 x)

def Grid2'.pos? (c : Coord) : Option (Grid2'.Pos h w) :=
  if hr : c.1 < h then
    if hc : c.2 < w then some (Fin.mk c.1 hr, Fin.mk c.2 hc) else none
  else
    none

def Grid2'.fold {β : Type} (g : Grid2' α h w) (f : β → Grid2'.Pos h w → α → β) (init : β) : β :=
  Nat.fold h (λ r hr acc =>
    Nat.fold w (λ c hc acc =>
      let p : Grid2'.Pos h w := (Fin.mk r hr, Fin.mk c hc)
      f acc p (g.get p)
    ) acc
  ) init

def Grid2'.foldM {β : Type} {m : Type → Type} [Monad m] (g : Grid2' α h w) (f : β → Grid2'.Pos h w → α → m β) (init : β) : m β :=
  Nat.foldM h (λ r hr acc =>
    Nat.foldM w (λ c hc acc =>
      let p : Grid2'.Pos h w := (Fin.mk r hr, Fin.mk c hc)
      f acc p (g.get p)
    ) acc
  ) init

def Grid2'.any (g : Grid2' α h w) (f : Grid2'.Pos h w → α → Bool) : Bool :=
  Nat.any h (λ r hr => Nat.any w (λ c hc => f (Fin.mk r hr, Fin.mk c hc) (g.get (Fin.mk r hr, Fin.mk c hc))))

def Grid2'.all (g : Grid2' α h w) (f : Grid2'.Pos h w → α → Bool) : Bool :=
  Nat.all h (λ r hr => Nat.all w (λ c hc => f (Fin.mk r hr, Fin.mk c hc) (g.get (Fin.mk r hr, Fin.mk c hc))))

end

structure Grid2 (α : Type) where
  height : Nat
  width : Nat
  grid : Grid2' α height width

section
variable {α : Type}

def Array2.toGrid2 (a : Array2 α) : Option (Grid2 α) :=
  let width := Option.getD (Option.map Array.size a[0]?) 0
  match Array.mapM (λ r => if hr : r.size = width then some (Vector.mk r hr) else none) a with
  | some rows => some { height := rows.size, width := width, grid := rows.toVector }
  | none => none

abbrev Grid2.Pos (g : Grid2 α) := Grid2'.Pos g.height g.width

def Grid2.pos? (g : Grid2 α) (c : Coord) : Option (Grid2.Pos g) :=
  Grid2'.pos? c

def Grid2.get (g : Grid2 α) (r : Fin g.height) (c : Fin g.width) : α :=
  Grid2'.get g.grid (r, c)

def Grid2.set (g : Grid2 α) (pos : Grid2.Pos g) (x : α) : Grid2 α :=
  { g with grid := Grid2'.set g.grid pos x }

def Grid2.fold {β : Type} (g : Grid2 α) (f : β → Grid2.Pos g → α → β) (init : β) : β :=
  Grid2'.fold g.grid f init

def Grid2.foldM {β : Type} {m : Type → Type} [Monad m] (g : Grid2 α) (f : β → Grid2.Pos g → α → m β) (init : β) : m β :=
  Grid2'.foldM g.grid f init

def Grid2.any (g : Grid2 α) (f : Grid2.Pos g → α → Bool) : Bool :=
  Grid2'.any g.grid f

def Grid2.all (g : Grid2 α) (f : Grid2.Pos g → α → Bool) : Bool :=
  Grid2'.all g.grid f

end

end Utils
