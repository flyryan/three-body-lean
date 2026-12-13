module

public import ThreeBody.SpaceContactUnique

/-! # Constructing the inner momentum and the two outside roots at contact -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {M : Masses} {p : Phase} {e a t k : ℝ} {z : ℝ → Phase}

lemma ray_root {α c : ℝ} (ha : 0 < α) (hc : 0 < c) {d : E} (hd : ‖d‖ = 1) :
    ∃ w : U, α * ‖w‖^2 / 8 - c = 0 ∧ ray w = d := by
  have hh : 0 < 8*c/α := by positivity
  obtain ⟨w,hw⟩ := Q_surjective ((8*c/α) • d)
  have he : ‖w‖^2 = 8*c/α := by
    rw [← Q_norm,hw,norm_smul,Real.norm_eq_abs,abs_of_pos hh,hd,mul_one]
  exact ⟨w,(impact_coefficient ha w).mpr he,by rw [ray_eq,he,hw,inv_smul_smul₀ hh.ne']⟩

lemma opposite_roots {x y z : E} (h : x = y) (g : y ≠ z) :
    ∃ u v : U, Q u = z-y ∧ Q v = x-z ∧ 0 < ‖u‖^2 ∧ 0 < ‖v‖^2 ∧ ‖u‖^2 = ‖v‖^2 := by
  obtain ⟨u,hu⟩ := Q_surjective (z-y)
  obtain ⟨v,hv⟩ := Q_surjective (x-z)
  refine ⟨u,v,hu,hv,?_⟩
  rw [← Q_norm,← Q_norm,hu,hv,h,norm_sub_rev z]
  have hs := norm_pos_iff.mpr (sub_ne_zero.mpr g)
  exact ⟨hs,hs,rfl⟩

lemma outside_pair {a : ℝ} (ha : 0 < a) (v : E) :
    a⁻¹ • ((a/2) • v - -((a/2) • v)) = v := by
  rw [show (a/2) • v - -((a/2) • v) = a • v by module,inv_smul_smul₀ ha.ne']

lemma position_of_gaps {q : Bodies E} (M : Masses)
    (h₁ : Q p.1.1 = q.2.1 - q.1) (h₃ : Q p.1.2.2 = q.1 - q.2.2) :
    pos M p = centered M q := by
  rw [pos,h₁,h₃,anchor]

lemma closed_of_gaps {q : Bodies E}
    (h₁ : Q p.1.1 = q.2.1 - q.1) (h₂ : Q p.1.2.1 = q.2.2 - q.2.1)
    (h₃ : Q p.1.2.2 = q.1 - q.2.2) : closure p = 0 := by
  rw [closure,h₁,h₂,h₃]
  abel

lemma Q_zero : Q 0 = 0 := norm_eq_zero.mp (by simp [Q_norm])

end ThreeBody.Space
