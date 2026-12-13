module

public import ThreeBody.Reversal

/-! # Every non-equilateral isosceles triangle with unequal base masses
has nearby scalene releases that exchange their two arms. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {Q : Bodies E} {s b τ : ℝ}

def base (Q : Bodies E) := d23 Q - d12 Q

lemma force_order {r d : ℝ} (hr : 0 < r) (hd : 0 < d) (hn : d^2-r^2 ≠ 0) :
    0 < (d^2-r^2)*((r^3)⁻¹-(d^3)⁻¹) := by
  rcases lt_or_gt_of_ne (show d ≠ r from fun h => hn (by rw [h,sub_self])) with h|h
  · exact mul_pos_of_neg_of_neg
      (sub_neg.mpr (pow_lt_pow_left₀ h hd.le (by decide)))
      (sub_neg.mpr ((inv_lt_inv₀ (by positivity) (by positivity)).mpr
        (pow_lt_pow_left₀ h hd.le (by decide))))
  exact mul_pos (sub_pos.mpr (pow_lt_pow_left₀ h hr.le (by decide)))
    (sub_pos.mpr ((inv_lt_inv₀ (by positivity) (by positivity)).mpr
      (pow_lt_pow_left₀ h hr.le (by decide))))

theorem signed_curvature (hm : M.m₂ ≠ M.m₃) (hq : triangle Q)
    (he : gap Q = 0) (hb : base Q ≠ 0) :
    0 < ((M.m₃-M.m₂)*base Q)*curvature M Q 0 := by
  have hg := Sundman.ordinary_triangle M hq
  have hr : 0 < ‖Q.2.1-Q.1‖ := hg.1
  have hd : 0 < ‖Q.2.2-Q.2.1‖ := hg.2.1
  have h : ‖Q.2.1-Q.1‖ = ‖Q.2.2-Q.1‖ := by
    unfold gap d12 d13 at he
    nlinarith [norm_nonneg (Q.2.2-Q.1)]
  rw [equal_arms M h]
  have hh : 0 < d23 Q := pow_pos hd _
  have hw := mul_pos (mul_pos (mul_pos M.grav
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hm.symm))) hh) (force_order hr hd hb)
  unfold base d23 d12 at *
  linarith only [hw]

/-- Direction of the crossing depends on the two base masses and
whether the base is longer or shorter than the arms. -/
theorem isosceles_near [CompleteSpace E] (hm : M.m₂ ≠ M.m₃) (hq : triangle Q)
    (he : gap Q = 0) (hb : base Q ≠ 0) (hτ : 0 < τ) :
    ∃ T ∈ Ioo 0 τ, ∀ᶠ X in 𝓝 Q, (M.m₃-M.m₂)*base Q * gap X < 0 →
      Reverses M (base Q) ((M.m₃-M.m₂)*base Q) T X := by
  have hh : 0 < base Q*base Q := mul_self_pos.mpr hb
  have hx : Extreme (base Q) Q := by
    unfold gap at he
    rw [Extreme,← sub_eq_zero.mp he]
    exact ⟨hh,hh⟩
  exact crossing_near hq he hx (signed_curvature hm hq he hb) hτ

end ThreeBody.Release
