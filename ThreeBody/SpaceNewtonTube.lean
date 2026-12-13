module

public import ThreeBody.SpaceNewtonSection

/-! # First-exit argument for simultaneous position and velocity bounds -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

variable {p v₀ a : ℝ → Triple3} {J : ℝ}

lemma increment {P V : ℝ → Triple3} (hx : x ∈ Icc (0:ℝ) 1) (hc : 0 ≤ α)
    (hP : ∀ u ∈ Icc (0:ℝ) x, HasDerivAt P (V u) u)
    (hV : ∀ u ∈ Icc (0:ℝ) x, ‖V u‖ ≤ α) : ‖P x‖ ≤ ‖P 0‖ + α := by
  have hg := (convex_Icc (0:ℝ) x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hP u hu).hasDerivWithinAt) hV (left_mem_Icc.mpr hx.1)
    (right_mem_Icc.mpr hx.1)
  rw [sub_zero,Real.norm_of_nonneg hx.1] at hg
  refine (norm_le_norm_sub_add (P x) (P 0)).trans ?_
  rw [add_comm]
  exact add_le_add le_rfl (hg.trans (mul_le_of_le_one_right hc hx.2))

variable (S : Section M F t h d ρ σ J p v₀ a) (H : Dynamics M F)
include S H

lemma Section.speed_bound (hx : x ∈ Icc (0:ℝ) 1)
    (he : ∀ u ∈ Icc (0:ℝ) x, ‖positionError F p t h u‖ ≤ ρ) :
    ‖velocityError F v₀ t h x‖ ≤ |h| * σ := by
  have hc : Icc (0:ℝ) x ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl hx.2
  refine (increment hx S.cost (P := velocityError F v₀ t h)
    (fun u hu => (S.change H (hc hu) (he u hu)).2)
    (fun u hu => S.force (hc hu) (he u hu))).trans ?_
  simpa only [velocityError,mul_zero,add_zero] using S.v₁

lemma Section.position_bound (hx : x ∈ Icc (0:ℝ) 1)
    (he : ∀ u ∈ Icc (0:ℝ) x, ‖positionError F p t h u‖ ≤ ρ) :
    ‖positionError F p t h x‖ ≤ ‖F t - p 0‖ + |h| * σ := by
  have hc : Icc (0:ℝ) x ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl hx.2
  have hm := increment hx (mul_nonneg (abs_nonneg h) S.speed) (P := positionError F p t h)
    (fun u hu => (S.change H (hc hu) (he u hu)).1)
    (fun _ hu => S.speed_bound H (hc hu) (fun v hv => he v ⟨hv.1,hv.2.trans hu.2⟩))
  simpa only [positionError,mul_zero,add_zero] using hm

theorem Section.stays (hx : x ∈ Icc (0:ℝ) 1) :
    ‖positionError F p t h x‖ < ρ := by
  have hp : Continuous p := continuous_iff_continuousAt.mpr fun u => (S.first u).continuousAt
  have hf : Continuous (fun u => ‖positionError F p t h u‖) :=
    ((H.cont.comp (continuous_const.add (continuous_const.mul continuous_id))).sub hp).norm
  let bad := {u : ℝ | ρ ≤ ‖positionError F p t h u‖}
  have hc : IsClosed bad := isClosed_le continuous_const hf
  have hz : ‖positionError F p t h 0‖ < ρ := by
    simpa only [positionError,mul_zero,add_zero] using
      (lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg (abs_nonneg h) S.speed)) S.q₀)
  by_contra! hfail
  obtain ⟨b,hb,hmin⟩ := (isCompact_Icc.inter_right hc).exists_isLeast ⟨x,hx,hfail⟩
  have hb' : ρ ≤ ‖positionError F p t h b‖ := hb.2
  obtain ⟨c,hc',hc₁⟩ := intermediate_value_Icc hb.1.1 hf.continuousOn ⟨hz.le,hb'⟩
  have he : ∀ u ∈ Icc (0:ℝ) b, ‖positionError F p t h u‖ ≤ ρ := by
    intro u hu
    by_cases hm : ρ ≤ ‖positionError F p t h u‖
    · have hl := hmin (show u ∈ Icc (0:ℝ) 1 ∩ bad from
        ⟨⟨hu.1,hu.2.trans hb.1.2⟩,hm⟩)
      have hr := hmin (show c ∈ Icc (0:ℝ) 1 ∩ bad from
        ⟨⟨hc'.1,hc'.2.trans hb.1.2⟩,hc₁.ge⟩)
      rw [le_antisymm hu.2 hl,←le_antisymm hc'.2 hr]
      exact hc₁.le
    exact le_of_not_ge hm
  exact (not_lt.mpr hb') ((S.position_bound H hb.1 he).trans_lt S.q₀)

theorem Section.enclosed (hx : x ∈ Icc (0:ℝ) 1) :
    Apart (F (t+h*x)) d ∧ ‖F (t+h*x)-p x‖ < ρ ∧
    ‖deriv F (t+h*x) - h⁻¹ • v₀ x‖ ≤ σ := by
  have he := S.stays H hx
  refine ⟨S.apart hx he.le,he,?_⟩
  have hv := S.speed_bound H hx (fun _ hu => (S.stays H ⟨hu.1,hu.2.trans hx.2⟩).le)
  apply le_of_mul_le_mul_left _ (abs_pos.mpr S.step)
  rw [←Real.norm_eq_abs,←norm_smul,smul_sub,smul_inv_smul₀ S.step]
  exact hv

end Newton

end ThreeBody.Space
