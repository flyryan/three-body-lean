module

public import ThreeBody.ShapeMinimum

/-! # A necessary lower bound for the inward speed at nonnegative energy -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
namespace Sundman

namespace Approach
variable {T e k a b t : ℝ} {good : ℝ → Prop} {I W K : ℝ → ℝ}
variable (H : Approach T e good I W K)
include H

theorem shrinking (he : 0 ≤ e) (ha : a ∈ Ico 0 T) : W a + e*a < 0 := by
  have hh : 2*W a+e*(T+a) < 0 := by
    by_contra! hn
    linarith only [H.positive _ ha,H.quadratic ha,mul_nonneg hn (sub_nonneg.mpr ha.2.le)]
  linarith only [hh,mul_le_mul_of_nonneg_left ha.2.le he]

/-- The negative of the excess in the radial inequality is monotone.
The radial factor W(t)+e*t extends over earlier binary collisions. -/
theorem comparison (he : 0 ≤ e)
    (hk : ∀ t ∈ Ioo 0 T, good t → k ≤ (K t/2-e) * Real.sqrt (I t)) :
    MonotoneOn (fun t => 2*e*I t + 2*k*Real.sqrt (I t) - (W t + e*t)^2) (Ico 0 T) := by
  let r := fun t => W t + e*t
  let g := fun t => 2*e*I t + 2*k*Real.sqrt (I t)
  let f := fun t => g t - (r t)^2
  have cg : ContinuousOn g (Icc 0 T) :=
    (continuousOn_const.mul H.size).add (continuousOn_const.mul H.size.sqrt)
  have cf : ContinuousOn f (Ico 0 T) :=
    (cg.mono Ico_subset_Icc_self).sub ((H.rate.add (continuousOn_const.mul continuousOn_id)).pow 2)
  intro a ha b hb hab
  change f a ≤ f b
  apply H.pieces.compare ha.1 hb.2.le hab
    (cf.mono (fun _ h => ⟨ha.1.trans h.1,h.2.trans_lt hb.2⟩))
  intro t ht hgood
  have hu : t ∈ Ioo 0 T := ⟨ha.1.trans_lt ht.1,ht.2.trans hb.2⟩
  have hi := H.positive t (Ioo_subset_Ico_self hu)
  have hroot := Real.sqrt_pos.mpr hi
  have h' := (div_le_iff₀ hroot).mpr (hk t hu hgood)
  have hr : r t < 0 := H.shrinking he (Ioo_subset_Ico_self hu)
  have dr : HasDerivAt r (K t/2+e*1) t :=
    (H.rate_deriv t hu hgood).add ((hasDerivAt_id' t).const_mul e)
  have di : HasDerivAt I (2*r t) t := H.size_deriv t hu hgood
  refine ⟨2*r t*(k/Real.sqrt (I t)-(K t/2-e)),
    mul_nonneg_of_nonpos_of_nonpos (by linarith only [hr]) (sub_nonpos.mpr h'),?_⟩
  convert! ((di.const_mul (2*e)).add
    ((di.sqrt hi.ne').const_mul (2*k))).sub (dr.pow 2) using 1
  field_simp
  ring

/-- The terminal inequality needs no shape or velocity limit. -/
theorem radial_bound (he : 0 ≤ e)
    (hk : ∀ t ∈ Ioo 0 T, good t → k ≤ (K t/2-e) * Real.sqrt (I t))
    (ha : a ∈ Ico 0 T) :
    2*e*I a + 2*k*Real.sqrt (I a) ≤ (W a + e*a)^2 := by
  let r := fun t => W t + e*t
  let g := fun t => 2*e*I t + 2*k*Real.sqrt (I t)
  let f := fun t => g t - (r t)^2
  have cg : ContinuousOn g (Icc 0 T) :=
    (continuousOn_const.mul H.size).add (continuousOn_const.mul H.size.sqrt)
  have hle (b : ℝ) (hb : b ∈ Ico a T) : f a ≤ g b :=
    le_trans (H.comparison he hk ha ⟨ha.1.trans hb.1,hb.2⟩ hb.1) (sub_le_self _ (sq_nonneg _))
  have hg : Tendsto g (𝓝[<] T) (𝓝 (g T)) :=
    (cg T (right_mem_Icc.mpr H.time.le)).mono_left
      (nhdsWithin_le_of_mem (mem_of_superset (Ico_mem_nhdsLT H.time) Ico_subset_Icc_self))
  have hh := ge_of_tendsto hg (eventually_of_mem (Ico_mem_nhdsLT ha.2) hle)
  simpa [f,g,r,H.collision,sub_nonpos] using hh

end Approach

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open Variational (independent)
variable {M : Masses} {F : Gaps} {T a t : ℝ} {q v : ℝ → Bodies E} {Q V : Bodies E}

theorem Total.radial_bound (H : Total M T q v) (he : 0 ≤ M.energyOf (q 0) (v 0)) :
    2*M.energyOf (q 0) (v 0)*M.spread (q 0) + 2*kappa M * Real.sqrt (M.spread (q 0)) ≤
      M.inward (q 0) (v 0)^2 := by
  obtain ⟨W,hw,A⟩ := H.scalar
  rw [Masses.inward,neg_sq,←hw]
  suffices hs : ∀ t ∈ Ioo 0 T, ordinary (q t) →
      kappa M ≤ (M.spread (v t) / 2 - M.energyOf (q 0) (v 0)) * Real.sqrt (M.spread (q t)) by
    simpa only [mul_zero,add_zero] using A.radial_bound he hs (left_mem_Ico.mpr H.time)
  intro s hs hg
  rw [← H.conservation (Ioo_subset_Ico_self hs) hg]
  simp only [Masses.energyOf,sub_sub_cancel]
  exact minimum M hg

theorem exclude_slow (he : 0 ≤ M.energyOf Q V)
    (hd : M.inward Q V ^ 2 <
      2*M.energyOf Q V*M.spread Q + 2*kappa M * Real.sqrt (M.spread Q)) :
    ¬EventuallyCollides M Q V := by
  rintro ⟨T,q,v,H,rfl,rfl⟩
  exact hd.not_ge (H.radial_bound he)

end Sundman

end ThreeBody
