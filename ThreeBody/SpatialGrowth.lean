module

public import ThreeBody.SpatialMoment
public import ThreeBody.SpaceTorque

/-! # A phase bound using only the velocity of the body outside a close pair -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

def allowance (M : Masses) (e d b : ℝ) := 1 + 12 * (b^2 + cap M e d / d + cap M e d)

lemma allowance_pos (M : Masses) (e b : ℝ) (hd : 0 < d) : 0 < allowance M e d b := by
  have := cap_pos M e hd
  unfold allowance
  positivity

theorem Valid.size_bound (H : Valid M e p) (hv : 0 < vol p) (hd : 0 < d)
    (h : Outside M d b p) : sizeSq p ≤ allowance M e d b * (1+R p) := by
  obtain ⟨x,y,z⟩ := (vol_pos p).mp hv
  have x' : r₁ p ≤ R p := by unfold R; linarith only [y,z]
  have y' : r₂ p ≤ R p := by unfold R; linarith only [x,z]
  have z' : r₃ p ≤ R p := by unfold R; linarith only [x,y]
  have hp := (cap_pos M e hd).le
  have h₂ := factor_bound (b := b) (v := ‖mom₂ M p‖^2) hd x y z hp x' y'
    (fun hh => pow_le_pow_left₀ (norm_nonneg _) (h.2.2 hh) 2)
    (fun _ hr hs a₁ a₂ a₃ => (H.momenta hr hs a₁ a₂ a₃).2.1)
  have h₃ := factor_bound (b := b) (v := ‖mom₃ M p‖^2) hd y z x hp y' z'
    (fun hh => pow_le_pow_left₀ (norm_nonneg _) (h.1 hh) 2)
    (fun _ hr hs a₂ a₃ a₁ => (H.momenta hr hs a₁ a₂ a₃).2.2)
  have h₁ := factor_bound (b := b) (v := ‖mom₁ M p‖^2) hd z x y hp z' x'
    (fun hh => pow_le_pow_left₀ (norm_nonneg _) (h.2.1 hh) 2)
    (fun _ hr hs a₃ a₁ a₂ => (H.momenta hr hs a₁ a₂ a₃).1)
  apply le_of_mul_le_mul_left _ (R_pos hv)
  unfold allowance
  linarith only [h₁,h₂,h₃,H.variance hv,R_nonneg p]

lemma radial_bound (p : Phase) : radial p ≤ sizeSq p := by
  have h (u v : U) : 2*⟪u,v⟫ ≤ ‖u‖^2 + ‖v‖^2 := by
    have hv := sq_nonneg ‖u-v‖
    rw [norm_sub_sq_real] at hv
    linarith only [hv]
  have he : 4 * radial p ≤ sizeSq p := by
    unfold radial sizeSq R r₁ r₂ r₃
    linarith only [h p.1.1 p.2.1,h p.1.2.1 p.2.2.1,h p.1.2.2 p.2.2.2]
  linarith only [he,sizeSq_nonneg p]

def inertia (M : Masses) (p : Phase) := M.spread (pos M p)

lemma inertia_cont (M : Masses) : Continuous (inertia M) := by
  have hs : Continuous (M.spread (E := E)) := by unfold Masses.spread Masses.relative; fun_prop
  exact hs.comp (pos_continuous M)

lemma Valid.inertia_eq (H : Valid M e p) :
    inertia M p = M.m₁*M.m₂/M.total * (r₁ p)^2 + M.m₂*M.m₃/M.total * (r₂ p)^2 +
      M.m₁*M.m₃/M.total * (r₃ p)^2 := by
  have ha := H.edges.1
  have hb := H.edges.2.1
  unfold leftGap at ha
  unfold rightGap at hb
  simp only [inertia,Masses.spread,Masses.relative,real_inner_self_eq_norm_sq,ha,hb,
    H.back,norm_neg,Q_norm,r₁,r₂,r₃]

end ThreeBody.Space
