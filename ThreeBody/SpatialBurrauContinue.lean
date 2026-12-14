module

public import ThreeBody.SpatialBurrauProgress

/-! # Simultaneous continuation of separation and escape -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Burrau
open Seven (masses initial)
variable {P Z : Triple3} {B C U W : E} {j : ℝ}

/-- The region is closed relative to any time interval of the flight,
including possible times where the velocities are undefined. -/
lemma closed (hf : ContinuousOn f (Icc T t)) :
    IsClosed ({u | Corridor (f u) (u-T)} ∩ Icc T t) := by
  have hx := (pair_cont.comp_continuousOn hf).norm
  have hy := (away_cont.comp_continuousOn hf).norm
  have hl := isClosed_Icc.isClosed_le (continuousOn_const (c := (1:ℝ)/648)) hx
  have hu := isClosed_Icc.isClosed_le hx (continuousOn_const (c := (2:ℝ)))
  have hd := isClosed_Icc.isClosed_le
    (f := fun u => 30+(u-T)) (by fun_prop) hy
  convert! (hl.inter hu).inter hd using 1
  ext s
  constructor
  · rintro ⟨⟨a,b,c⟩,hs⟩
    exact ⟨⟨⟨hs,a⟩,⟨hs,b⟩⟩,hs,c⟩
  rintro ⟨⟨⟨hs,a⟩,⟨_,b⟩⟩,_,c⟩
  exact ⟨⟨a,b,c⟩,hs⟩

theorem Stretch.extend (h : Stretch f T t) :
    {u | Corridor (f u) (u-T)} ∈ 𝓝[>] t := by
  have hf := (h.velocity _ (right_mem_Icc.mpr h.time)).continuousAt
  have hx := (pair_cont.continuousAt.comp hf).norm
  have hy := (away_cont.continuousAt.comp hf).norm
  have ha : ContinuousAt (fun u => 30+(u-T)) t := by fun_prop
  have hh : 30+(t-T) < ‖away (f t)‖ := by linarith only [h.time,h.progress]
  apply mem_nhdsWithin_of_mem_nhds
  filter_upwards [hx.eventually_const_lt h.inside.1,hx.eventually_lt_const h.inside.2,
    ha.eventually_lt hy hh] with u hl hu hd
  exact ⟨hl.le,hu.le,hd.le⟩

structure Launch (f : ℝ → Triple3) (D : Set ℝ) (T : ℝ) : Prop where
  energy : ∃ e ≤ -12, Flight masses e D f
  time : T ∈ D
  ordinary : Sundman.ordinary (f T)
  departure : Departing (f T) (deriv f T)

theorem Launch.continue (H : Launch f D T) (ht : t ∈ D) (ht' : T ≤ t) : Stretch f T t := by
  obtain ⟨e,he,A⟩ := H.energy
  have hd := A.interval.Icc_subset H.time ht
  let L := {u | Corridor (f u) (u-T)}
  have step (s : ℝ) (hs : s ∈ Icc T t) (hh : Icc T s ⊆ L) : Stretch f T s := by
    have hr (u : ℝ) (hu : u ∈ Icc T s) :=
      (A.laws u (hd (Icc_subset_Icc_right hs.2 hu))).regular
        (Corridor.regular (hh hu) (sub_nonneg.mpr hu.1))
    exact ⟨hs.1,H.departure,fun _ hu => hh hu,
      fun u hu => (hr u hu).1.le.trans he,fun u hu => (hr u hu).2.1.hasDerivAt,
      fun u hu => (hr u hu).2.2⟩
  have hc := closed (f := f) (T := T) (t := t)
    (fun u hu => (A.laws _ (hd hu)).cont.continuousWithinAt)
  have hi : T ∈ L := by
    change Corridor (f T) (T-T)
    rw [sub_self]
    exact H.departure.corridor (((A.laws T H.time).regular H.ordinary).1.le.trans he)
  exact step t (right_mem_Icc.mpr ht') (hc.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset hi
    (fun s hs hh => (step s (Ico_subset_Icc_self hs) hh).extend))

end Burrau

end ThreeBody.Space
