module

public import ThreeBody.SpaceEarlyRotation

/-! # Continuation by the closed interval argument. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
namespace Burrau
open Seven (masses initial)
namespace Early

variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S t s z u v a b c d r e k : ℝ}
lemma closed (hf : ContinuousOn f (Icc T t)) :
    IsClosed ({s | Region (f s)} ∩ Icc T t) := by
  have hx := (pair_cont.comp_continuousOn hf).norm
  have hy := (away_cont.comp_continuousOn hf).norm
  have hl := isClosed_Icc.isClosed_le (continuousOn_const (c := (1:ℝ)/288)) hx
  have hu := isClosed_Icc.isClosed_le hx (continuousOn_const (c := (6:ℝ)/5))
  have hd := isClosed_Icc.isClosed_le (continuousOn_const (c := (47:ℝ)/10)) hy
  convert! (hu.inter hd).inter hl using 1
  ext s
  constructor
  · rintro ⟨⟨⟨a,b⟩,c⟩,hs⟩
    exact ⟨⟨⟨hs,a⟩,⟨hs,b⟩⟩,hs,c⟩
  rintro ⟨⟨⟨hs,a⟩,⟨_,b⟩⟩,_,c⟩
  exact ⟨⟨⟨a,b⟩,c⟩,hs⟩

theorem Reach.extend (h : Reach f T t) :
    {s | Region (f s)} ∈ 𝓝[>] t := by
  have hf := (h.velocity _ (right_mem_Icc.mpr h.time)).continuousAt
  have hx := (pair_cont.continuousAt.comp hf).norm
  have hy := (away_cont.continuousAt.comp hf).norm
  have hh : 47/10 < ‖away (f t)‖ := by linarith only [h.time,h.progress]
  apply mem_nhdsWithin_of_mem_nhds
  filter_upwards [hx.eventually_const_lt h.inside.1,hx.eventually_lt_const h.inside.2,
    hy.eventually_const_lt hh] with s hl hu hd
  exact ⟨⟨hu.le,hd.le⟩,hl.le⟩

structure Launch (f : ℝ → Triple3) (D : Set ℝ) (T : ℝ) : Prop where
  energy : ∃ e ≤ -64/5, Flight masses e D f
  time : T ∈ D
  ordinary : Sundman.ordinary (f T)
  departure : Leaving (f T) (deriv f T)

theorem Launch.continue (H : Launch f D T) (ht : t ∈ D) (ht' : T ≤ t) : Reach f T t := by
  obtain ⟨e,he,A⟩ := H.energy
  have hd := A.interval.Icc_subset H.time ht
  let L := {u | Region (f u)}
  have step (s : ℝ) (hs : s ∈ Icc T t) (hh : Icc T s ⊆ L) : Reach f T s := by
    have hr (u : ℝ) (hu : u ∈ Icc T s) :=
      (A.laws u (hd (Icc_subset_Icc_right hs.2 hu))).regular
        ((Region.apart (hh hu)).ordinary (by norm_num))
    exact ⟨hs.1,H.departure,fun _ hu => hh hu,
      fun u hu => (hr u hu).1.le.trans he,fun u hu => (hr u hu).2.1.hasDerivAt,
      fun u hu => (hr u hu).2.2⟩
  have hc := closed (f := f) (T := T) (t := t)
    (fun u hu => (A.laws _ (hd hu)).cont.continuousWithinAt)
  have hi : T ∈ L := by
    exact H.departure.region (((A.laws T H.time).regular H.ordinary).1.le.trans he)
  exact step t (right_mem_Icc.mpr ht') (hc.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset hi
    (fun s hs hh => (step s (Ico_subset_Icc_self hs) hh).extend))

end Early

end Burrau

end ThreeBody.Space
