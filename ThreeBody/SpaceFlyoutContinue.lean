module

public import ThreeBody.SpaceFlyoutRotation

/-! # The bounds persist up to every regular or singular candidate time. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open Burrau
namespace Flyout

variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S t s z u v a b c d r e k L j : ℝ}
lemma offset_cont (M : Masses) : Continuous (offset M) := by
  unfold offset
  exact (continuous_fst.sub continuous_snd.fst).sub (pair_cont.const_smul (right M))

lemma closed (M : Masses) (j : ℝ) (hp : 0 < L) (hf : ContinuousOn f (Icc T t)) :
    IsClosed ({s | Region M L j (f s)} ∩ Icc T t) := by
  have hx := (pair_cont.comp_continuousOn hf).norm
  have hy := ((offset_cont M).comp_continuousOn hf).norm
  have hl := isClosed_Icc.isClosed_le (continuousOn_const (c := floorRadius M j)) hx
  have hu := isClosed_Icc.isClosed_le hx (continuousOn_const (c := L))
  have hd := isClosed_Icc.isClosed_le (continuousOn_const (c := 4*L)) hy
  convert! (hd.inter hu).inter hl using 1
  ext s
  constructor
  · rintro ⟨⟨⟨a,b,_⟩,c⟩,hs⟩
    exact ⟨⟨⟨hs,a⟩,⟨hs,b⟩⟩,hs,c⟩
  rintro ⟨⟨⟨hs,a⟩,⟨_,b⟩⟩,_,c⟩
  exact ⟨⟨⟨a,b,hp⟩,c⟩,hs⟩

theorem Reach.extend (h : Reach M L v j e f T t) :
    {s | Region M L j (f s)} ∈ 𝓝[>] t := by
  have hf := (h.velocity _ (right_mem_Icc.mpr h.time)).continuousAt
  have hx := (pair_cont.continuousAt.comp hf).norm
  have hy := ((offset_cont M).continuousAt.comp hf).norm
  have hh : 4*L < ‖offset M (f t)‖ :=
    lt_of_le_of_lt (le_add_of_nonneg_right
      (mul_nonneg h.initial.test.pace.le (sub_nonneg.mpr h.time))) h.progress
  apply mem_nhdsWithin_of_mem_nhds
  filter_upwards [hx.eventually_const_lt h.inside.1,hx.eventually_lt_const h.inside.2,
    hy.eventually_const_lt hh] with s hl hu hd
  exact ⟨⟨hd.le,hu.le,h.initial.test.length⟩,hl.le⟩

structure Launch (M : Masses) (L v j e : ℝ) (f : ℝ → Triple3) (D : Set ℝ) (T : ℝ) : Prop where
  energy : ∃ h ≤ e, Flight M h D f
  time : T ∈ D
  ordinary : Sundman.ordinary (f T)
  departure : Ready M L v j e (f T) (deriv f T)

theorem Launch.continue (H : Launch M L v j e f D T) (ht : t ∈ D) (ht' : T ≤ t) : Reach M L v j e f T t := by
  obtain ⟨E₀,he,A⟩ := H.energy
  have hd := A.interval.Icc_subset H.time ht
  let R := {u | Region M L j (f u)}
  have step (s : ℝ) (hs : s ∈ Icc T t) (hh : Icc T s ⊆ R) : Reach M L v j e f T s := by
    have hr (u : ℝ) (hu : u ∈ Icc T s) :=
      (A.laws u (hd (Icc_subset_Icc_right hs.2 hu))).regular
        ((Region.apart (hh hu)).ordinary H.departure.test.margin)
    exact ⟨hs.1,H.departure,fun _ hu => hh hu,
      fun u hu => (hr u hu).1.le.trans he,fun u hu => (hr u hu).2.1.hasDerivAt,
      fun u hu => (hr u hu).2.2⟩
  have hc := closed M j H.departure.test.length (f := f) (T := T) (t := t)
    (fun u hu => (A.laws _ (hd hu)).cont.continuousWithinAt)
  have hi : T ∈ R := by
    exact H.departure.region (((A.laws T H.time).regular H.ordinary).1.le.trans he)
  exact step t (right_mem_Icc.mpr ht') (hc.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset hi
    (fun s hs hh => (step s (Ico_subset_Icc_self hs) hh).extend))
end Flyout

end ThreeBody.Space
