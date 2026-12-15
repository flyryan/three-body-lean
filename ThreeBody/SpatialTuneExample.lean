module

public import ThreeBody.SpatialTuneNarrow

/-! # A rational launch with a uniform positive gap and infinitely many extremely close passes -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Shooting.Slow
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt clearance Floor)
open RadialPhase (Leg Frequency Clock lenz pairing instant)
open Tilt (mass initial axis base normal)
variable {D D' : Set ℝ} {Q V P Z : Triple3} {f g : ℝ → Triple3}
  {x y w W U A B C : E} {L v l h θ : ℝ} {p q : ℝ}

namespace CloseExample

/-- Every launch in this band has complete future Newtonian motion.
The inner separation always exceeds 2 × 10⁻¹⁹ and drops below 10⁻¹⁸
arbitrarily late, in units of its initial length. -/
structure Misses (k : ℝ) (D : Set ℝ) (f : ℝ → Triple3) : Prop where
  launch : MaximalFlight mass initial (Tilt.velocity 1 k) D f
  energy : mass.energyOf initial (Tilt.velocity 1 k) < -(2/3)
  future : ∀ t ≥ 0, t ∈ D ∧ Sundman.ordinary (f t) ∧
    HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f) (mass.accel (f t)) t ∧
    500+49/50*t ≤ ‖jacobi mass f t‖ ∧ 498 ≤ separation (f t) ∧
    2/10^19 < lengthAt f t ∧ lengthAt f t ≤ 11/10
  approaches : ∀ T, ∃ t > T, RadialPhase.Low (lengthAt f) t ∧ lengthAt f t < 1/10^18

theorem example_of_launch (h : k ∈ band) (g : MaximalFlight mass initial (Tilt.velocity 1 k) D f) :
    Misses k D f := by
  have R : Trial 1 k D f := ⟨g,le_rfl,small h⟩
  obtain ⟨α,hα⟩ := R.exists_ray
  let F : Sweep 1 k := ⟨D,f,α,R,hα⟩
  refine ⟨g,negative h,?_,approaches h F⟩
  intro t ht
  obtain ⟨hd,hs,hr,he⟩ := F.duration ht
  have hl := lower h F ht
  have ho := (F.regular ht).mpr ((by norm_num : (0:ℝ) < 2/10^19).trans hl)
  obtain ⟨hv,ha⟩ := (unitLine.catalog F).newton t ht ho
  rw [mul_one] at he
  exact ⟨hd,ho,hv,ha,he,hs,hl,hr⟩

theorem interval (h : k ∈ band) : ∃ D f, Misses k D f := by
  obtain ⟨D,f,g⟩ := spatial mass initial (Tilt.velocity 1 k) Tilt.ordinary
  exact ⟨D,f,example_of_launch h g⟩

/-- With p = 1 and k = −0.000001805 every specified position and velocity
is rational. -/
theorem rational : ∃ D f, Misses (-(1805/10^9)) D f := interval (by norm_num [band])

end CloseExample

end Tidal.Shooting.Slow

end ThreeBody.Space
