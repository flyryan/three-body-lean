module

public import ThreeBody.SpatialFloor

/-! # The new time coordinate covers the whole real line in both directions -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {v w₁ : ℝ → Sphere} {u b d : ℝ} {B A : Sphere}

lemma reading_rewind (M : Masses) (e : ℝ) (z : ℝ → Phase) (t : ℝ) :
    reading M e (rewind z) t = reading M e z (-t) := by
  simp only [reading,scaleRate,clock_rewind,rewind,β_rev,R_rev,height,sizeSq_rev,neg_sq]

lemma meter_rewind (M : Masses) (e : ℝ) (z : ℝ → Phase) (t : ℝ) :
    meter M e (rewind z) t = -meter M e z (-t) := by
  simp only [meter,reading_rewind]
  rw [intervalIntegral.integral_comp_neg (reading M e z),neg_zero,intervalIntegral.integral_symm]

namespace Run
variable (H : Run M e z)
include H

theorem meter_above : ¬ BddAbove (range (meter M e z)) := by
  intro hb
  obtain ⟨b,hb',h⟩ := H.meter_floor hb
  have hc : BddAbove (lifetime M e z) := by
    refine ⟨1/b,?_⟩
    rintro _ ⟨t,rfl⟩
    rcases le_total 0 t with ht|ht
    · exact barrier_time (h t ht) hb'
    exact (H.increasing.monotone ht).trans (by rw [clock_zero]; positivity)
  obtain ⟨u,hu,hu'⟩ := ((eventually_ge_atTop 0).and
    ((H.perimeter_zero hc).eventually (gt_mem_nhds hb'))).exists
  exact hu'.not_ge ((h u hu).trans (barrier_le_R _ _))

theorem meter_below : ¬ BddBelow (range (meter M e z)) := by
  rintro ⟨a,ha⟩
  apply H.past.meter_above
  refine ⟨-a,?_⟩
  rintro _ ⟨t,rfl⟩
  rw [meter_rewind,neg_le_neg_iff]
  exact ha (mem_range_self _)

theorem meter_onto : Function.Surjective (meter M e z) := by
  have hh := (isPreconnected_univ.image (meter M e z) H.meter_cont.continuousOn).ordConnected
  rw [image_univ] at hh
  exact range_eq_univ.mp (whole_line hh H.meter_above H.meter_below)

end Run

def access (M : Masses) (e : ℝ) (z : ℝ → Phase) : ℝ → ℝ := Function.invFun (meter M e z)

namespace Run
variable (H : Run M e z)
include H

lemma access_meter (u : ℝ) : access M e z (meter M e z u) = u :=
  Function.leftInverse_invFun H.meter_strict.injective u

lemma meter_access (s : ℝ) : meter M e z (access M e z s) = s :=
  Function.rightInverse_invFun H.meter_onto s

lemma access_zero : access M e z 0 = 0 := by simpa only [meter_zero] using H.access_meter 0

lemma access_strict : StrictMono (access M e z) := by
  intro a b h
  rwa [←H.meter_strict.lt_iff_lt,H.meter_access,H.meter_access]

lemma access_onto : Function.Surjective (access M e z) := fun u => ⟨_,H.access_meter u⟩

lemma access_cont : Continuous (access M e z) :=
  (H.access_strict.isEmbedding_of_ordConnected (by rw [range_eq_univ.mpr H.access_onto]; infer_instance)).continuous

lemma access_deriv (s : ℝ) :
    HasDerivAt (access M e z) (reading M e z (access M e z s))⁻¹ s :=
  HasDerivAt.of_local_left_inverse H.access_cont.continuousAt (H.meter_deriv _)
    (H.reading_pos _).ne' (Eventually.of_forall H.meter_access)

end Run

end ThreeBody.Space
