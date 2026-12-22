import PhaseRegionFinal

/-! Effective masses for the directed base and the doubled altitude. -/
namespace Three.PhaseKinetic
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {a b₀ : ℝ}


def factor (m : Data) (t : Edge) (j : Bool) :=
  if j then Axial.b m t else Axial.a m t

def mu (m : Data) (t : Edge) (j : Bool) :=
  factor m t j / (2*m.mass)

lemma total (m : Data) : 0<2*m.mass := mul_pos zero_lt_two m.mass_pos

lemma positive (m : Data) (t : Edge) (j : Bool) : 0<mu m t j := by
  apply div_pos _ (total m)
  cases j
  · exact Axial.apos m t
  exact Axial.bpos m t

lemma cancel (m : Data) (t : Edge) (j : Bool) :
    2*m.mass*mu m t j=factor m t j := by
  exact mul_div_cancel₀ _ (total m).ne'

lemma base (w : twin m t=Jacobi.opposite m (Axial.right t)) :
    mu m t false=twin m t/2 := by
  apply mul_left_cancel₀ (total m).ne'
  rw [cancel]
  cases t <;>
    simp only [factor,Axial.a,twin,apex,Axial.left,Axial.right,Jacobi.opposite,
      Data.mass,Bool.false_eq_true,ite_false] at w ⊢ <;> rw [w] <;> ring

lemma altitude (m : Data) (t : Edge) :
    mu m t true=twin m t*apex m t/(2*m.mass) := rfl

end
end Three.PhaseKinetic
