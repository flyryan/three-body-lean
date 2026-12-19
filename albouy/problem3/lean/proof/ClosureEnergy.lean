import ClosureCorrection

/-! Positive rescaling of the positions corrects the energy exactly, even for zero velocity. -/
namespace Three.Closure
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Incidence Curve Sphere MvPolynomial Filter Topology
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}
  {Q : Ideal CartesianRing} {d : ℕ} {W : Set (V ℝ)}
  {Z : Set Snapshot} {q₀ : State} {z u v₀ : Point}


def pot (m : Data) (x : Point) := m.potential (m.body x)
def kin (m : Data) (u : Point) := m.kinetic (m.body u)
def factor (m : Data) (h : ℝ) (x u : Point) := pot m x/(kin m u-h)

lemma pot_pos (m : Data) (k : Apart x) : 0<pot m x := by
  have p (i) : 0<RealPhase.dist x i := lt_of_le_of_ne (Real.sqrt_nonneg _) (k i).symm
  rw [pot,Place.energy_q]
  exact add_pos (add_pos (div_pos (mul_pos (mul_pos m.hG m.h₁) m.h₂) (p .x))
    (div_pos (mul_pos (mul_pos m.hG m.h₂) m.h₃) (p .y)))
    (div_pos (mul_pos (mul_pos m.hG m.h₁) m.h₃) (p .z))

lemma pot_scale (m : Data) (x : Point) (k : 0<a) : pot m (a • x)=pot m x/a := by
  have s (t : Edge) : RealPhase.dist (a • x) t=a*RealPhase.dist x t :=
    Place.lengthScale (Axial.scale a t false x) k
  simp only [pot,Place.energy_q,s,div_eq_mul_inv,mul_inv_rev]
  ring

lemma exact_energy (k : Apart x) (p : 0<kin m u-h) :
    m.energy (m.body (factor m h x u • x)) (m.body u)=h := by
  have z := pot_pos m k
  have g : 0<factor m h x u := div_pos z p
  change kin m u-pot m (factor m h x u • x)=h
  rw [pot_scale m _ g,factor,div_div_eq_mul_div,mul_div_cancel_left₀ _ z.ne',sub_sub_cancel]

lemma on_level (j : r∈m.shell h 0) : kin m r.2.pair-h=pot m r.1.pair := by
  rw [kin,pot,m.centered_body j.1.2.2,m.centered_body j.1.2.1,←j.2.1,Data.energy,
    sub_sub_cancel]

lemma normal_scale (j : r∈m.shell h 0) : factor m h r.1.pair r.2.pair=1 := by
  rw [factor,on_level j,div_self (pot_pos m (r.1.admissible.mpr j.1.1)).ne']

end
end Three.Closure
