import JacobiMotion

/-! The mass opposite an edge. We use the physical labels 12, 23 and 13
in that order. -/
namespace Three.Jacobi
noncomputable section
open Umbilic RealPhase RealPhase.Fibre
variable {E : Type} [Field E] {m : Data} {g : Mix E} {c : ℝ →+* E}
  {i j k : I}

def opposite (m : Data) : Edge → ℝ
  | .x => m.m₃
  | .y => m.m₁
  | .z => m.m₂

def invMass (c : ℝ →+* E) (m : Data) (i) := c (opposite m (Mix.edge i))⁻¹

lemma pos_inv [LinearOrder E] [IsStrictOrderedRing E] (c : ℝ →+* E) (m : Data) (i) :
    0 < invMass c m i := by
  apply positive c
  apply inv_pos.mpr
  fin_cases i
  · exact m.h₃
  · exact m.h₁
  exact m.h₂

def entry (m : Data) (i j : I) :=
  ![m.cl (Mix.edge j),m.cr (Mix.edge j),m.cl (Mix.edge j)+m.cr (Mix.edge j)] i

lemma entries (p : g.Fits m c) (i j) :
    g.dir i*g.dir j+g.alt i*g.alt j=c (entry m i j) := by
  fin_cases i
  · change g.a*g.dir j+0*g.alt j=c (m.cl (Mix.edge j))
    rw [zero_mul,add_zero,p.column₁]
  · exact (p.column₂ j).symm
  change (g.a+g.c)*g.dir j+g.b*g.alt j=c (m.cl (Mix.edge j)+m.cr (Mix.edge j))
  rw [add_mul,add_assoc,map_add,p.column₁,p.column₂]

lemma self (p : g.Fits m c) (x : j≠i) (y : k≠i) (z : k≠j) :
    g.dir i ^ 2+g.alt i ^ 2=invMass c m j+invMass c m k := by
  rw [sq,sq,entries p,invMass,invMass,←map_add]
  apply congrArg c
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | exact (x rfl).elim | exact (y rfl).elim | exact (z rfl).elim |
      simp [entry,Mix.edge,Data.cl,Data.cr,opposite,add_comm]

lemma shared (p : g.Fits m c) (x : j≠i) (y : k≠i) (z : k≠j) :
    (g.dir i*g.dir k+g.alt i*g.alt k)^2=(invMass c m j)^2 := by
  rw [entries p,invMass,←map_pow,←map_pow]
  apply congrArg c
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | exact (x rfl).elim | exact (y rfl).elim | exact (z rfl).elim |
      simp [entry,Mix.edge,Data.cl,Data.cr,opposite]

end
end Three.Jacobi
