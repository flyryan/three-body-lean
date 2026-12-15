module

public import ThreeBody.SpaceFlyoutTuneCommand

/-! # An effective unique launch at fixed speed or fixed energy -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Arithmetic Burrau
open Tidal.Shooting
open Tidal.Shooting.Tilt (mass initial base normal)
namespace Enclosures
namespace Tune
open Detect (cut cut_in)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {z : ℝ → Phase}
  {p k l e t s r : ℝ} {a : Number} {i j m n b : ℕ} {u : ℚ}
variable {d : Dial} {g : ℝ → ℝ} {w : Number} {c : Number}

def tunedSpeed (a : Number) (ha : 1 ≤ a.val) := inverseName (fixed a ha) ⟨_,fixed_ok ha⟩ (known 0) exact_zero

theorem speed_iff (ha : 1 ≤ a.val) :
    (∃ D f, Tilt.Chosen a.val k D f) ↔ k = (tunedSpeed a ha).val :=
  tuned_iff (fixed_ok ha)

def tunedEnergy (a : Number) (he : -(2/3) ≤ a.val) : Number × Number :=
  let c := inverseName (level a) ⟨_,level_ok he⟩ (known 0) exact_zero
  (drive a c,c)

theorem on_level (he : -(2/3) ≤ a.val) (hw : |w.val| ≤ 499/50000) :
    let c := calibrate (level a) (level_ok he) w hw
    mass.energyOf initial (Tilt.velocity (drive a c).val c.val) = a.val := by
  dsimp only
  rw [drive_eq]
  exact energy he (calibrate_match (level_ok he) hw).1

theorem energy_ready (he : -(2/3) ≤ a.val) :
    Slow.selects (tunedEnergy a he).1.val (tunedEnergy a he).2.val ∧
    mass.energyOf initial (Tilt.velocity (tunedEnergy a he).1.val
      (tunedEnergy a he).2.val) = a.val :=
  ⟨tuned_ok (level_ok he),on_level he exact_zero⟩

theorem energy_iff (he : -(2/3) ≤ a.val) :
    (∃ D f, Tilt.Chosen p k D f ∧
      mass.energyOf initial (Tilt.velocity p k) = a.val) ↔
    p = (tunedEnergy a he).1.val ∧ k = (tunedEnergy a he).2.val := by
  obtain ⟨h,h'⟩ := energy_ready he
  constructor
  · rintro ⟨D,f,hf,heq⟩
    exact Slow.energy_unique ⟨D,f,hf⟩ h (heq.trans h'.symm)
  rintro ⟨rfl,rfl⟩
  obtain ⟨D,f,hf⟩ := h
  exact ⟨D,f,hf,h'⟩

/-- Finite-precision names for a single trajectory at a prescribed
total energy. The lower bound for the BC distance is pointwise. -/
theorem physical (he : -(2/3) ≤ a.val) :
    let y := tunedEnergy a he
    let V := points (speed y.1 y.2)
    mass.energyOf (points X) V = a.val ∧
    ∃ D f, MaximalFlight mass (points X) V D f ∧
      (∀ t ≥ 0, t ∈ D ∧ Sundman.ordinary (f t) ∧
        HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f) (mass.accel (f t)) t ∧
        500 + 9/10*y.1.val*t ≤ ‖Tidal.Ejection.jacobi mass f t‖ ∧
        signed f t < 0) ∧
      Tendsto (Tidal.BoundedPair.turn f) atTop (𝓝 0) ∧
      Tidal.BoundedPair.SmallVisits f ∧ ¬ Tidal.Detection.Hyperbolic mass D f := by
  dsimp only
  rw [x_eq,speed_eq]
  obtain ⟨⟨D,f,h⟩,hh⟩ := energy_ready he
  exact ⟨hh,D,f,h.run,fun _ ht => ⟨h.future ht,h.never ht,(h.newton ht).1,
    (h.newton ht).2,h.growth ht,h.negative ht⟩,h.limit,h.visits,h.no_floor⟩

end Tune
end Enclosures

end ThreeBody.Space
