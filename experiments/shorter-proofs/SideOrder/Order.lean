module

public import SideOrder.Impulse

/-! # A first tie is impossible, even at alignment -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Release.Planar
open ThreeBody.Uniform Relabel
open Scalene (Plane)
variable {s t T σ : ℝ} {Q V : Bodies Plane} {M : Masses} {q v : ℝ → Bodies Plane}

/-- A function positive to the left cannot first vanish with positive slope. -/
lemma boundary {f : ℝ → ℝ} {d : ℝ} (h : s < t) (hp : ∀ u ∈ Ioo s t, 0 < f u)
    (hd : HasDerivAt f d t) (ht : f t ≤ 0) : f t = 0 ∧ d ≤ 0 := by
  have hlim := hd.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t))
  have hzero := le_antisymm ht (ge_of_tendsto hlim
    (eventually_of_mem (Ioo_mem_nhdsLT h) fun _ hu => (hp _ hu).le))
  refine ⟨hzero,le_of_tendsto (hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE t)) ?_⟩
  filter_upwards [Ioo_mem_nhdsLT h] with u hu
  rw [slope_def_field,hzero,sub_zero]
  exact (div_neg_of_pos_of_neg (hp u hu) (sub_neg.mpr hu.2)).le

lemma Arc.keep (H : Arc M σ T q v) (hm : heavy M)
    (hs : 0 ≤ s) (ho : sorted (q s)) (hi : v s = 0 ∨ inward σ (q s) (v s)) :
    ∀ t ∈ Icc s T, sorted (q t) := by
  have hw : Icc s T ⊆ Icc 0 T := Icc_subset_Icc_left hs
  let g := fun t => min (A (q t)) (B (q t))
  have cont : ContinuousOn g (Icc s T) := fun t ht =>
    ((A_deriv (H.speed t (hw ht))).continuousAt.min
      (A_deriv (cycle_deriv (H.speed t (hw ht)))).continuousAt).mono_left nhdsWithin_le_nhds
  intro u hu
  by_contra bad
  have compact := cont.lowerSemicontinuousOn.isCompact_inter_preimage_Iic isCompact_Icc 0
  obtain ⟨t,⟨ht,fail⟩,firstTime⟩ := compact.exists_isMinOn (f := id)
    ⟨u,hu,le_of_not_gt (fun h => bad (lt_min_iff.mp h))⟩ continuousOn_id
  change g t ≤ 0 at fail
  have st : s < t := ht.1.lt_of_ne fun he => by
    rw [← he] at fail
    exact fail.not_gt (lt_min ho.1 ho.2)
  have before (w : ℝ) (h : w ∈ Ioo s t) : sorted (q w) := by
    apply lt_min_iff.mp (show 0 < g w from ?_)
    by_contra! hh
    exact h.2.not_ge (firstTime (show w ∈ Icc s T ∩ g ⁻¹' Iic 0 from
      ⟨⟨h.1.le,h.2.le.trans ht.2⟩,hh⟩))
  obtain ⟨hp,hj,hjk,hkp⟩ := (H.gain hm hs ht.2 st before hi).1
  have hv := H.speed t (hw ht)
  have area_nonneg : 0 ≤ S σ (q t) := ge_of_tendsto
    ((S_deriv σ hv).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_of_mem (Ioo_mem_nhdsLT st) fun w h =>
      (H.positive w ⟨hs.trans h.1.le,h.2.trans_le ht.2⟩).le)
  obtain ⟨hx,hy,hz⟩ := Sundman.lengths (H.free t (hw ht))
  have x : 0 < d12 (q t) := sq_pos_of_pos hx
  have y : 0 < d23 (q t) := sq_pos_of_pos hy
  have z : 0 < d13 (q t) := sq_pos_of_pos hz
  rcases min_le_iff.mp fail with tie|tie
  · obtain ⟨he,hd⟩ := boundary st (fun w h => (before w h).1) (A_deriv hv) tie
    have eq := first σ (q t) (v t)
    rw [he,mul_zero,sub_zero] at eq
    exact (mul_nonpos_of_nonneg_of_nonpos area_nonneg hd).not_gt
      (eq.symm ▸ add_pos (mul_pos (add_pos z x) hp) (mul_pos y hjk))
  obtain ⟨he,hd⟩ := boundary (f := fun w => B (q w)) st
    (fun w h => (before w h).2) (A_deriv (cycle_deriv hv)) tie
  have eq := second σ (q t) (v t)
  rw [he,mul_zero,sub_zero] at eq
  exact (mul_nonpos_of_nonneg_of_nonpos area_nonneg hd).not_gt
    (eq.symm ▸ add_pos (mul_pos (add_pos x y) hj) (mul_pos z hkp))

end ThreeBody.Release.Planar
