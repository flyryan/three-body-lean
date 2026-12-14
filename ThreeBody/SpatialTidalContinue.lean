module

public import ThreeBody.SpatialTidalTransfer

/-! # Keeping the pair separated on the full future interval of a maximal motion -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal
open Burrau Flyout
variable {P Z : Triple3} {B C U W : E} {j v l : ℝ}

namespace Bounds
variable {b : Bounds M}

def tube (b : Bounds M) (P Q : Triple3) :=
  b.gap P/2 ≤ b.gap Q ∧ ‖pair Q‖ ≤ b.L ∧ b.minimum ≤ ‖pair Q‖

lemma gap_cont (b : Bounds M) : Continuous b.gap :=
  (Flyout.offset_cont M).norm.sub continuous_const

lemma closed (b : Bounds M) (hf : ContinuousOn f (Icc T t)) :
    IsClosed ({s | b.tube (f T) (f s)} ∩ Icc T t) := by
  have hx := (pair_cont.comp_continuousOn hf).norm
  have hy := b.gap_cont.comp_continuousOn hf
  have hl := isClosed_Icc.isClosed_le (continuousOn_const (c := b.minimum)) hx
  have hu := isClosed_Icc.isClosed_le hx (continuousOn_const (c := b.L))
  have hd := isClosed_Icc.isClosed_le (continuousOn_const (c := b.gap (f T)/2)) hy
  convert! (hd.inter hu).inter hl using 1
  ext s
  constructor
  · rintro ⟨⟨a,b,c⟩,hs⟩
    exact ⟨⟨⟨hs,a⟩,⟨hs,b⟩⟩,hs,c⟩
  rintro ⟨⟨⟨hs,a⟩,⟨_,b⟩⟩,_,c⟩
  exact ⟨⟨a,b,c⟩,hs⟩

lemma Arc.extend (h : b.Arc f T t) :
    {s | b.tube (f T) (f s)} ∈ 𝓝[>] t := by
  have hf := (h.velocity _ (right_mem_Icc.mpr h.time)).continuousAt
  have hx := (pair_cont.continuousAt.comp hf).norm
  have hy := b.gap_cont.continuousAt.comp hf
  have hh : b.gap (f T)/2 < b.gap (f t) := by
    linarith only [h.initial.clear,h.growth,mul_nonneg b.pace.le (sub_nonneg.mpr h.time)]
  apply mem_nhdsWithin_of_mem_nhds
  filter_upwards [hx.eventually_const_lt h.inside.1,hx.eventually_lt_const h.inside.2,
    hy.eventually_const_lt hh] with s hl hu hd
  exact ⟨hd.le,hu.le,hl.le⟩

/-- Use the test at any regular time of the maximal physical motion. -/
theorem Check.extend (h : b.Check (f T) (deriv f T)) (H : MaximalFlight M Q V D f)
    (hT : T ∈ D) (ht : t ∈ D) (ht' : T ≤ t) : b.Arc f T t := by
  have hd := H.flight.interval.Icc_subset hT ht
  let R := {u | b.tube (f T) (f u)}
  have step (s : ℝ) (hs : s ∈ Icc T t) (hh : Icc T s ⊆ R) : b.Arc f T s := by
    have hz (u : ℝ) (hu : u ∈ Icc T s) : b.Zone (f u) :=
      ⟨lt_of_lt_of_le (by linarith only [h.clear]) (hh hu).1,(hh hu).2.1,(hh hu).2.2⟩
    have hr (u : ℝ) (hu : u ∈ Icc T s) :=
      (H.flight.laws u (hd (Icc_subset_Icc_right hs.2 hu))).regular (hz u hu).ordinary
    exact ⟨hs.1,h,hz,fun u hu => (hr u hu).2.1.hasDerivAt,fun u hu => (hr u hu).2.2⟩
  have hc := b.closed (f := f) (T := T) (t := t)
    (fun u hu => (H.flight.laws _ (hd hu)).cont.continuousWithinAt)
  have hi : T ∈ R := ⟨by linarith only [h.clear],h.inside.2.le,h.inside.1.le⟩
  exact step t (right_mem_Icc.mpr ht') (hc.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset hi
    (fun s hs hh => (step s (Ico_subset_Icc_self hs) hh).extend))

end Bounds

end Tidal

end ThreeBody.Space
