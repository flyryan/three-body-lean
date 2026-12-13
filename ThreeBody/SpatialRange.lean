module

public import ThreeBody.SpatialCollapse

/-! # The physical interval, its boundary, and its collision times -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Classical Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

/-- Position relative to the center of mass, extended by zero off the open
time interval. Only the boundary values represent a physical limit. -/
def orbit (M : Masses) (e : ℝ) (z : ℝ → Phase) (t : ℝ) :=
  if t ∈ lifetime M e z then place M e z t else 0

lemma inside (ht : t ∈ lifetime M e z) : orbit M e z t = place M e z t := ite_eq_left ht

namespace Run
variable (H : Run M e z)
include H

lemma near (ht : t ∈ lifetime M e z) : orbit M e z =ᶠ[𝓝 t] place M e z :=
  eventually_of_mem (H.live_open.mem_nhds ht) fun _ hu => inside hu

lemma starts : orbit M e z 0 = pos M (z 0) ∧ speed M e z 0 = vel M (z 0) := by
  rw [inside (at_zero M e z)]
  simpa only [clock_zero] using H.sync 0

lemma physical_clear (ht : t ∈ lifetime M e z) :
    ∀ᶠ v in 𝓝[≠] t, Sundman.ordinary (orbit M e z v) := by
  have hi := H.inverse_cont ht
  have hu := hi.eventually (eventually_nhdsWithin_iff.mp (H.clear (inverse M e z t)))
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [H.live_open.mem_nhds ht,hu] with s hs hv hne
  rw [inside hs,H.ordinary]
  apply hv
  change inverse M e z s ≠ inverse M e z t
  exact fun he => hne ((H.forth hs).symm.trans ((congrArg (clock M e z) he).trans (H.forth ht)))

theorem finite_contacts (ha : a ∈ lifetime M e z) (hb : b ∈ lifetime M e z) :
    {s ∈ Icc a b | ¬Sundman.ordinary (orbit M e z s)}.Finite := by
  apply ((H.finitely_many (inverse M e z a) (inverse M e z b)).image (clock M e z)).subset
  rintro s ⟨hs,hn⟩
  have ht := H.live_interval.out ha hb hs
  rw [inside ht,H.ordinary] at hn
  refine ⟨inverse M e z s,⟨⟨?_,?_⟩,hn⟩,H.forth ht⟩
  · rw [←H.increasing.le_iff_le,H.forth ha,H.forth ht]
    exact hs.1
  rw [←H.increasing.le_iff_le,H.forth ht,H.forth hb]
  exact hs.2

lemma physical_start (ht : Ico 0 T ⊆ lifetime M e z) :
    Sundman.Pieces T (fun u => Sundman.ordinary (orbit M e z u)) := by
  intro u hu
  obtain ⟨s,hs,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((H.physical_clear (ht hu)).filter_mono (nhdsGT_le_nhdsNE _))
  exact ⟨s,hs,fun _ h' => h h'⟩

lemma precedes : Ico 0 (tip M e z) ⊆ lifetime M e z := by
  intro u hu
  obtain ⟨v,hv,h⟩ := exists_lt_of_lt_csSup
    (show (lifetime M e z).Nonempty from ⟨0,at_zero _ _ _⟩) hu.2
  exact H.live_interval.out (at_zero M e z) hv ⟨hu.1,h.le⟩

variable (hb : BddAbove (lifetime M e z))
include hb

lemma end_outside : tip M e z ∉ lifetime M e z := by
  rintro ⟨s,hs⟩
  exact (H.below_tip hb s).ne hs

lemma inverse_top : Tendsto (inverse M e z) (𝓝[<] (tip M e z)) atTop := by
  apply Filter.tendsto_atTop.mpr
  intro a
  filter_upwards [Ioo_mem_nhdsLT (H.below_tip hb a),Ioo_mem_nhdsLT (H.positive_tip hb)]
    with s hs h
  rw [← H.increasing.le_iff_le,H.forth (H.precedes (Ioo_subset_Ico_self h))]
  exact hs.1.le

theorem end_limit : Tendsto (orbit M e z) (𝓝[<] (tip M e z)) (𝓝 0) := by
  apply ((H.collapse hb).comp (H.inverse_top hb)).congr'
  filter_upwards [Ioo_mem_nhdsLT (H.positive_tip hb)] with s hs
  exact (inside (H.precedes (Ioo_subset_Ico_self hs))).symm

lemma end_zero : orbit M e z (tip M e z) = 0 := ite_eq_right (H.end_outside hb)

theorem end_cont : ContinuousOn (orbit M e z) (Icc 0 (tip M e z)) := by
  intro t ht
  rcases ht.2.eq_or_lt with he|he
  · rw [he]
    have hh : ContinuousWithinAt (orbit M e z) (Iio (tip M e z)) (tip M e z) := by
      rw [ContinuousWithinAt,H.end_zero hb]
      exact H.end_limit hb
    exact (continuousWithinAt_insert_self.mpr hh).mono fun u hu =>
      hu.2.eq_or_lt.elim (fun he => Or.inl he) (fun h => Or.inr h)
  have h := H.precedes (show t ∈ Ico 0 (tip M e z) from ⟨ht.1,he⟩)
  exact ((H.place_cont h).congr (H.near h).symm).continuousWithinAt

end Run

end ThreeBody.Space
