module

public import ThreeBody.FlyAnchor

/-! # A finite budget for all future changes of the inner angular momentum -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Escape.Lift
variable {T S t r a b c d e k u : ℝ}

variable {z w : ℝ → Phase} {p q : Phase} {L R A B C δ : ℝ}

def torque (p : Phase) := area (base p) (tide p)

lemma polar_identity (u v : ℂ) : ⟪u,v⟫^2 + area u v ^ 2 = ‖u‖^2 * ‖v‖^2 := by
  rw [complex_dot,Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
  unfold area
  ring

lemma area_bound (u v : ℂ) : |area u v| ≤ ‖u‖ * ‖v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,← polar_identity]
  exact le_add_of_nonneg_left (sq_nonneg _)

lemma momentum_cont : Continuous momentum := by unfold momentum area root rate; fun_prop

lemma torque_bound (h : high p) : |torque p| ≤ 400 / height p ^ 2 := by
  refine (area_bound (base p) (tide p)).trans ?_
  have he := mul_le_mul ((base_norm p).trans_le h.2) (forces_far h).1 (norm_nonneg _)
    (by norm_num : (0:ℝ) ≤ 100)
  exact he.trans (by rw [← mul_div_assoc];norm_num)

namespace Run
variable (H : Run z T)
include H

lemma dmomentum (ht : t ∈ Icc 0 T) :
    HasDerivAt (momentum ∘ z) (length (z t) * torque (z t)) t := by
  have hh := area_deriv (H.du ht) (H.dw ht)
  have he (x : ℂ) : area x x = 0 := by unfold area; ring
  simp only [Function.comp_apply,he,zero_add,area_tide] at hh
  exact hh

variable (G : Leaving (z 0))
include G

lemma momentum_growth (ht : t ∈ Icc 0 T) (hc : |c| ≤ 1) :
    ∃ b, HasDerivAt (fun s => c * momentum (z s) - 2000 / height (z s)) b t ∧ 0 ≤ b := by
  have hh := H.far G ht
  have hy : 0 < height (z t) := lt_of_lt_of_le (by norm_num) hh.1
  refine ⟨_,((H.dmomentum ht).const_mul c).sub
    ((hasDerivAt_const t (2000:ℝ)).div (H.dheight ht) hy.ne'),?_⟩
  have hw : |c * torque (z t)| ≤ 400 / height (z t)^2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (torque_bound hh)
  rw [le_div_iff₀ (sq_pos_of_pos hy)] at hw
  have he : 0 ≤ c * torque (z t) * height (z t)^2 + 2000 * drift (z t) := by
    linarith only [hw,mul_le_mul_of_nonneg_right (neg_le_abs (c * torque (z t)))
      (sq_nonneg (height (z t))),(H.stay G ht).1]
  field_simp
  linarith only [mul_nonneg (length_nn (z t)) he]

theorem momentum_bound (ht : t ∈ Icc 0 T) :
    |momentum (z t)-momentum (z 0)| ≤ 2000 / height (z 0) := by
  have hm (c : ℝ) (hc : |c| ≤ 1) :
      c * momentum (z 0) - 2000/height (z 0) ≤ c * momentum (z t) - 2000/height (z t) :=
    Escape.increasing (f := fun s => c * momentum (z s) - 2000/height (z s)) ht.1
      (fun _ hs => H.momentum_growth G (Icc_subset_Icc_right ht.2 hs) hc)
  have hh : 0 < height (z t) := by linarith only [(H.far G ht).1]
  have hp : 0 < 2000/height (z t) := by positivity
  exact abs_le.mpr ⟨by linarith only [hm 1 (by norm_num),hp],
    by linarith only [hm (-1) (by norm_num),hp]⟩

lemma momentum_sq (ht : t ∈ Icc 0 T) : momentum (z t)^2 ≤ length (z t) := by
  have he := area_bound (root (z t)) (rate (z t))
  have hh := he.trans (mul_le_of_le_one_right (norm_nonneg _) (H.rate_bound G ht))
  exact (sq_abs (momentum (z t))).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hh _)

end Run

end ThreeBody.Release.Escape.Lift
