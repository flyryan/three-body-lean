module

public import ThreeBody.SpaceFlyoutHolds

/-! # Positive excess kinetic energy and linear escape -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace BoundedPair
open Detection (outerRadius innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos)
open Ejection (separation jacobi radialSpeed radialAccel weight force Pass Law reserve Journey)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}
/-- A complete future ray, with linear separation of A and bounded BC.
Inner collisions are permitted, with the prescribed continuation. -/
def Outcome (D : Set ℝ) (f : ℝ → Triple3) : Prop :=
  Ejection.Ejected D f ∧ ∃ T B, 0 < B ∧ ∀ t ≥ T, innerRadius (f t) ≤ B

/-- Kept separately to make the lack of a lower bound on BC explicit. -/
structure Tail (M : Masses) (e L : ℝ) (D : Set ℝ) (f : ℝ → Triple3) (T v : ℝ) : Prop where
  pos : 0 < L
  pace : 0 < v
  room : 2*e + 2*binding M/L < outerMass M*v^2
  future : Ici T ⊆ D
  short : ∀ t ≥ T, innerRadius (f t) < L
  grows : ∀ t ≥ T, rho M f T + v*(t-T) ≤ rho M f t
  far : L < rho M f T
  speed : ∀ t ≥ T, v < radialSpeed M f t

theorem Opening.departure (i : Opening M e L f T) (H : Journey M e D f)
    (ht : T ∈ D) : ∃ v, v^2 = Ejection.reserve (Detection.gravity M) (clearance M L f)
      (radialSpeed M f) T ∧ Tail M e L D f T v := by
  obtain ⟨v,hv,he⟩ := i.start.speed
  have full : Ici T ⊆ D := by
    intro t ht'
    obtain ⟨s,hs,hst⟩ := not_bddAbove_iff.mp (i.unbounded H ht) t
    exact H.interval.Icc_subset ht hs ⟨ht',hst.le⟩
  have hf (t : ℝ) (ht' : T ≤ t) :=
    i.forward H.toFlight hv he ht' (H.interval.Icc_subset ht (full ht'))
  refine ⟨v,he,i.pos,hv,?_,full,fun _ hu => i.holds H.toFlight hu
    (H.interval.Icc_subset ht (full hu)),?_,sub_pos.mp i.start.far,fun t ht => (hf t ht).2.1⟩
  · rw [he,mul_div_assoc]
    linarith only [i.bound]
  intro u hu
  have hi := (hf u hu).1
  unfold clearance at hi
  linarith only [hi]

lemma Tail.outcome (i : Tail M e L D f T v) : Outcome D f := by
  refine ⟨⟨max T (2*T),v/2,div_pos i.pace two_pos,
    (Ici_subset_Ici.mpr (le_max_left _ _)).trans i.future,?_⟩,
    ⟨T,L,i.pos,fun t ht => (i.short t ht).le⟩⟩
  intro t ht
  obtain ⟨hs,hw⟩ := max_le_iff.mp ht
  have hf : rho M f t - L ≤ separation (f t) := below M (i.short t hs).le
  linarith only [mul_le_mul_of_nonneg_left hw i.pace.le,i.far,i.grows t hs,hf]

lemma Tail.extra (i : Tail M e L D f T v) : 2*e < outerMass M*v^2 :=
  (lt_add_of_pos_right _ (div_pos (mul_pos two_pos (binding_pos M)) i.pos)).trans i.room

lemma Tail.farther (i : Tail M e L D f T v) :
    Tendsto (rho M f) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_left _ (rho M f T)
    ((tendsto_atTop_add_const_right _ (-T) tendsto_id).const_mul_atTop i.pace))
  filter_upwards [eventually_ge_atTop T] with t ht
  simpa only [id_eq,sub_eq_add_neg] using i.grows t ht

end BoundedPair
end Tidal

end ThreeBody.Space
