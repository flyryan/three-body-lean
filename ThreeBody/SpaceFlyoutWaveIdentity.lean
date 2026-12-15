module

public import ThreeBody.SpaceFlyoutWaveDerivative

/-! # Canceling the oscillator identity in a proposed residual -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave.Sparse
variable {s l p b e : ℝ} {x : State} {W : ℝ → State} {N : ℕ} {z w : ℂ}
def Mode.a₁ : Mode := {a := 1}
def Mode.b₁ : Mode := {b := 1}
def Mode.c₁ : Mode := {c := 1}
def Mode.d₁ : Mode := {d := 1}

namespace Row

def mean (r : Row) : Row := ⟨r.data.filter (fun t => t.mode.turn == 0)⟩

def relation : Row :=
  atom Mode.a₁ * atom Mode.c₁ + atom Mode.b₁ * atom Mode.d₁ - number 2

lemma relation_zero (hx : Region x p b) : relation.val x = 0 := by
  have hs := speed_pos hx
  rw [relation,sub_val,add_val,mul_val hs,mul_val hs,atom_val,atom_val,atom_val,atom_val,
    number_val]
  simp only [Mode.a₁,Mode.b₁,Mode.c₁,Mode.d₁,Mode.val,pow_zero,pow_one,zpow_zero,
    mul_one,one_mul,show Mode.sign false=1 from rfl]
  push_cast
  exact sub_eq_zero.mpr (split_unit x hx.unit)

end Row

def Band.correction (f : Band) : Band :=
  ⟨f.order+1, Row.scale (f.order/4)
    ((f.row.mean * Row.atom {e := 1}) * Row.relation)⟩

lemma Band.correction_zero (hx : Region x p b) (f : Band) :
    f.correction.val x = 0 := by
  simp only [correction,val,Row.scale_val,Row.mul_val (speed_pos hx),
    Row.relation_zero hx,mul_zero]

def Series.correction (P : Series) : Series := ⟨P.data.map Band.correction⟩

lemma Series.correction_zero (hx : Region x p b) (P : Series) :
    P.correction.val x = 0 := by
  simp only [correction,val]
  induction P.data with
  | nil => rfl
  | cons f ts ih =>
    rw [List.map_cons,cons,Band.correction_zero hx,ih,add_zero]

def Series.residual (C : Config) (v : Rates) (P : Series) : Jet :=
  P.test C v + Jet.pure P.correction

theorem Series.residual_ok {C : Config} {v : Rates} (hx : Region x p b)
    (hp : C.speed.Allows p) (hv : v.Valid C x b) (P : Series) :
    (P.residual C v).Holds C x b ((x.torque:ℂ)+x.χ*P.val x+P.rate x) := by
  apply ((P.test_ok hx hp hv).add (Jet.pure_val C x b P.correction)).revalue
  rw [P.correction_zero hx,rate];ring

end Tidal.Shooting.Wave.Sparse

end ThreeBody.Space
