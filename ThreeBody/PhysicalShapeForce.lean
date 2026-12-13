module

public import ThreeBody.ShapeEnvelope

/-! # Force comparison in terms of the three actual side lengths -/
@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace ThreeBody
open ThreeBody.Uniform

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Q V Z : Bodies E} {M : Masses} {F : Gaps}

namespace Gaps
variable (F : Gaps)

lemma term {a : ℝ} (ha : 0 < a) (b k : ℝ) (x y u v : E) :
    k/a/‖x+(b/a) • y‖^3 * ‖u+(b/a) • v‖^2 =
      k/‖a • x+b • y‖^3 * ‖a • u+b • v‖^2 := by
  rw [separation ha,separation ha]
  simp only [mul_pow,div_eq_mul_inv,mul_inv]
  field_simp

lemma quadratic (x y u v : E) :
    (F.frame.force x y).Q u v =
      F.k*F.p/‖F.u x y‖^3*‖F.u u v‖^2 + F.k*F.q/‖F.w x y‖^3*‖F.w u v‖^2 +
        F.k*F.s/‖F.u x y + F.w x y‖^3*‖F.u u v+F.w u v‖^2 := by
  rw [Euler.force_eq,F.uw,F.uw]
  simp [Euler.lam,Euler.sep,frame,Fin.sum_univ_succ]
  rw [term F.ha,term F.hb,term (add_pos F.ha F.hb)]
  unfold Gaps.u Gaps.w
  ring

theorem force_reference (Q : Bodies E) (he : equilateral Z) :
    (F.frame.force (F.project Q).1 (F.project Q).2).Q (F.project Z).1 (F.project Z).2 =
      F.k * d12 Z * (F.p/‖Q.2.1-Q.1‖^3+F.q/‖Q.2.2-Q.2.1‖^3+F.s/‖Q.2.2-Q.1‖^3) := by
  simp only [quadratic,project,ux,wx,gap_sum]
  obtain ⟨h₁,h₂⟩ := he
  simp only [d12,d23,d13] at h₁ h₂
  unfold leftGap rightGap d12
  rw [← h₂,← h₁]
  ring

end Gaps

namespace Masses
variable (M : Masses)

/-- Smallest of the three coefficients in the pair formula for inertia. -/
def light := min (M.m₁*M.m₂/M.total) (min (M.m₂*M.m₃/M.total) (M.m₁*M.m₃/M.total))
def factor := M.m₁*M.m₂*M.m₃/M.total

lemma light_pos : 0 < M.light := lt_min
  (div_pos (mul_pos M.h₁ M.h₂) M.total_pos)
  (lt_min (div_pos (mul_pos M.h₂ M.h₃) M.total_pos)
    (div_pos (mul_pos M.h₁ M.h₃) M.total_pos))

lemma factor_pos : 0 < M.factor := div_pos (mul_pos (mul_pos M.h₁ M.h₂) M.h₃) M.total_pos

lemma light_le (h : M.Represents F) : M.light ≤ F.p ∧ M.light ≤ F.q ∧ M.light ≤ F.s := by
  rw [h.1,h.2.1,h.2.2.1]
  exact ⟨min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩

lemma factor_eq (h : M.Represents F) : F.d^2 = M.factor := by
  rw [F.dsq,h.1,h.2.1,h.2.2.1,factor]
  have ht := M.total_pos
  field_simp
  unfold total
  ring

theorem force_spread_at {a : ℝ} (h : M.Represents F) (hq : triangle Q) (he : equilateral Z)
    (ha : a ≤ Round.score Q) :
    d12 Z * (M.light*Round.multiplier a * (1-Round.score Q) * M.binding Q) ≤
    M.spread Q *
      (F.frame.force (F.project Q).1 (F.project Q).2).Q (F.project Z).1 (F.project Z).2 -
      M.spread Z*M.binding Q := by
  obtain ⟨hp,hb,hc⟩ := M.light_le h
  obtain ⟨hx,hy,hz⟩ := Sundman.lengths (Sundman.ordinary_triangle M hq)
  have hk : M.binding Q = F.k*(F.p/‖Q.2.1-Q.1‖+F.q/‖Q.2.2-Q.2.1‖+F.s/‖Q.2.2-Q.1‖) := by
    rw [h.2.2.2,h.1,h.2.1,h.2.2.1,Sundman.binding_eq]
  have hi (Q : Bodies E) : M.spread Q = F.p*d12 Q+F.q*d23 Q+F.s*d13 Q := by
    simp only [spread,relative,h.1,h.2.1,h.2.2.1,d12,d23,d13,real_inner_self_eq_norm_sq]
  have hu := Round.force_at hp hb hc M.light_pos hx hy hz ha (Round.score_eq hq)
  have hv := mul_le_mul_of_nonneg_left hu
    (mul_nonneg F.hk.le (show 0 ≤ d12 Z from sq_nonneg _))
  rw [hi Q,hi Z,← he.2,← he.1,F.force_reference Q he,hk]
  unfold d12 d23 d13
  unfold d12 at hv
  linarith only [hv]

theorem force_spread (h : M.Represents F) (hq : triangle Q) (he : equilateral Z) :
    d12 Z * (M.light/2 * (1-Round.score Q) * M.binding Q) ≤
    M.spread Q *
      (F.frame.force (F.project Q).1 (F.project Q).2).Q (F.project Z).1 (F.project Z).2 -
      M.spread Z*M.binding Q := by
  have hh := M.force_spread_at h hq he (Round.score_range hq).1.le
  rw [Round.multiplier_zero] at hh
  linarith only [hh]

end Masses
end ThreeBody
