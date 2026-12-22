/-! ## The diameter and the square root of inertia are comparable -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Tail.Run
open Tidal.LongRange Tidal.LongRange.Inertia Tidal.Ejection

variable (x : Run) {t : ℝ}

def span := spanAt x.f
def C := Real.sqrt (Sundman.weight x.M)

lemma Cpos : 0 < x.C := Real.sqrt_pos.mpr (weight_pos _)

lemma diameter (t) : x.span t = max (x.rot.rot.r t) (max (x.r t) (x.rot.r t)) := by
  unfold span spanAt Tidal.Ejection.diameter
  rw [norm_sub_rev (x.f t).2.2 (x.f t).1]
  rfl

lemma perm : x.rot.span = x.span := by
  funext t
  rw [diameter,diameter]
  change max (x.r t) (max (x.rot.r t) (x.rot.rot.r t)) = _
  ac_rfl

lemma edge (t) : x.r t ≤ x.span t := by
  rw [diameter]
  exact le_trans (le_max_left _ _) (le_max_right _ _)

lemma triangle (t) : x.span t ≤ x.r t + x.rot.r t := by
  rw [diameter]
  refine max_le ?_ (max_le (le_add_of_nonneg_right (x.rot.nonneg t))
    (le_add_of_nonneg_left (x.nonneg t)))
  have h := dist_triangle (x.f t).2.1 (x.f t).2.2 (x.f t).1
  simp only [dist_eq_norm] at h
  rw [norm_sub_rev (x.f t).2.1 (x.f t).2.2,norm_sub_rev (x.f t).2.2 (x.f t).1] at h
  exact h

lemma diameter_bound (ht : 0 ≤ t) : x.q t ≤ x.C*x.span t := by
  have hp := x.Cpos
  have h := (x.nonneg t).trans (x.edge t)
  apply le_of_sq_le_sq _ (mul_nonneg hp.le h)
  rw [x.qsq ht,mul_pow,C,Real.sq_sqrt (weight_pos _).le,Sundman.weight]
  rw [p, inertiaAt,Masses.spread,Masses.relative]
  simp only [real_inner_self_eq_norm_sq,add_mul]
  have m := x.M.total_pos
  have i := x.M.h₁
  have j := x.M.h₂
  have k := x.M.h₃
  have a := x.rot.rot.edge t
  have b := x.rot.edge t
  rw [perm,perm] at a
  rw [perm] at b
  rw [norm_sub_rev (x.f t).2.2 (x.f t).1]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (x.rot.rot.nonneg t) a 2) (by positivity))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (x.nonneg t) (x.edge t) 2) (by positivity)))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (x.rot.nonneg t) b 2) (by positivity))

lemma edge_bound : ∃ a > 0, ∀ t ≥ 0, x.r t ≤ a*x.q t := by
  have hm := x.frame.μ_pos
  have h := Real.sqrt_pos.mpr hm
  refine ⟨_,inv_pos.mpr h,?_⟩
  intro t ht
  rw [inv_mul_eq_div,le_div_iff₀ h]
  apply le_of_sq_le_sq _ (x.qpos ht).le
  rw [mul_pow,Real.sq_sqrt hm.le,x.qsq ht,←frameI,Binary.Path.I,mul_comm]
  exact le_add_of_nonneg_right (mul_nonneg x.frame.ν_pos.le (sq_nonneg _))

lemma scale : ∃ a > 0, ∀ t ≥ 0, x.span t ≤ a*x.q t := by
  obtain ⟨a,ha,hu⟩ := x.edge_bound
  obtain ⟨b,hb,hv⟩ := x.rot.edge_bound
  rw [scalar] at hv
  refine ⟨_,add_pos ha hb,?_⟩
  intro t ht
  rw [add_mul]
  exact (x.triangle t).trans (add_le_add (hu t ht) (hv t ht))

end ThreeBody.Space.Tail.Run
end
end
