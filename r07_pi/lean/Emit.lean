import Separation

/- Data export for the independent byte machine. Nothing in the proof
   library imports this module. All addresses here exclude the input. -/
namespace Scatter.Emit
open Gap.Unbounded Diamond

def number : Stage → Nat
  | .s0 => 0 | .s1 => 1 | .s2 => 2 | .s3 => 3

def code : Op → Nat
  | .H => 0 | .A => 1 | .P => 2 | .B => 3 | .D => 4 | .E => 5 | .F => 6 | .G => 7

def name : Node → Nat
  | .core i k => 9*number i + code k
  | .tip i => 9*number i + 8
  | .out => 36

def row (s : Scene B) (r : Row) : List Nat :=
  [name r.n,r.birth,r.last,r.cut,len r,left s.plan r s.d,right s.plan r s.d]

def event (c : Copy) : List Nat := [name c.name,c.tick,c.src,c.len,c.dst]

def emit (kind : Nat) (s : Scene B) : IO Unit :=
  IO.println s!"[{kind},{B},{s.rows.map (row s)},{(s.log 0).map event}]"

end Scatter.Emit

open Scatter Scatter.Emit

def main : IO Unit := do
  for d in List.range 128 do
    if h : 6784+d < 6912 then emit 0 (middle _ ⟨Nat.le_add_right _ _,h⟩)
  for d in List.range 256 do
    if h : 7488+d < 7744 then
      emit 1 (upper _ (Nat.le_add_right _ _) h)
      emit 2 (blockPlan (7488+d) (Nat.le_add_right _ _))
  emit 3 (Scatter.clear 7744 (by decide))
