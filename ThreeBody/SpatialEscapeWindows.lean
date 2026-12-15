module

public import ThreeBody.SpatialEscapeImprovement

/-! # Escape and recurring collisions for the close launch -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Endpoint
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R α β l m h γ : ℝ} {n i : ℕ}

open Flyout (left right left_pos right_pos outerMass outer_pos)
open Detection (rho innerRadius outerRadius positive_gravity)
open Ejection (separation radialSpeed radialAccel jacobi force Journey)

namespace Close
open Ejection.Line (pt Inline)
open Ejection.Recurrent (system)

/-- All velocities at and above 5/2, including launches of negative,
zero and positive total energy. -/
theorem distant (hv : 5/2 ≤ v) (H : MaximalFlight system positions (velocities v) D f) :
    Ici 0 ⊆ D ∧ ∀ t ≥ 0, innerRadius (f t) < 21/20 ∧
      5/4 + (16/25)*t ≤ rho system f t ∧ 29/40 + (16/25)*t ≤ separation (f t) := by
  obtain ⟨u,he,hx⟩ := (acceptance hv).future H
  rw [payment] at he
  have hq : 25/4 ≤ v^2 := by nlinarith only [hv]
  have hu : 16/25 ≤ u := by nlinarith only [hx.speed,hq,he]
  have h₀ : rho system f 0 = 5/4 := by
    change outerRadius system (f 0) = _
    rw [H.position,radius]
  refine ⟨hx.full,fun t ht => ⟨hx.pair _ ht,?_,?_⟩⟩
  · have hh := hx.away _ ht
    rw [h₀,sub_zero] at hh
    exact (add_le_add_right (mul_le_mul_of_nonneg_right hu ht) _).trans hh
  have hh := hx.apart ht
  rw [h₀,sub_zero,sizes.2.1] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hu ht]

theorem collisions (hv : 5/2 ≤ v) (H : MaximalFlight system positions (velocities v) D f)
    (hs : 2 ≤ s) :
    ∃ u ∈ Ioo s (s+3), (f u).2.1 = (f u).2.2 := by
  obtain ⟨hf,hh⟩ := distant hv H
  obtain ⟨hq,hw⟩ := aligned v
  refine Ejection.Line.hit H hq hw (by linarith) (hf (by exact show 0 ≤ s by linarith))
    (hf (by exact show 0 ≤ s+3 by linarith)) (d:=2) (B:=21/20) (k:=5/4)
    (by norm_num) ?_ ?_ ?_ (by norm_num)
  · intro t ht
    linarith only [hs,ht.1,(hh t (by linarith only [hs,ht.1])).2.2]
  · exact fun t ht => (hh t (by linarith only [hs,ht.1])).1.le
  norm_num [gm,Detection.attraction,system]

theorem release (hv : 5/2 ≤ v) :
    ∃ D f, MaximalFlight system positions (velocities v) D f ∧
      BoundedPair.Outcome D f ∧
      Optimized system (system.energyOf positions (velocities v)) f 0 ∧
      (∀ L, ¬ BoundedPair.Opening system (system.energyOf positions (velocities v)) L f 0) ∧
      ∀ s ≥ 2, ∃ u ∈ Ioo s (s+3), (f u).2.1 = (f u).2.2 := by
  obtain ⟨D,f,H,ho,_⟩ := (acceptance hv).verified ordinary
  exact ⟨D,f,H,ho,((acceptance hv).certified H).best (H.flight.laws _ H.flight.origin),
    fails_at_every_length H,fun _ hs => collisions hv H hs⟩

end Close

end Tidal.Endpoint

end ThreeBody.Space
