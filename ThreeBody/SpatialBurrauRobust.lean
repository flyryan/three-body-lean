module

public import ThreeBody.SpatialBurrauPermanent

/-! # Escape for every launch in an explicit eighteen-dimensional box -/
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

/-- All independent position and velocity errors covered by a single
validated integration. There is no restriction on angular momentum. -/
theorem ReachesBox.permanent {ε : ℚ} (h : ReachesBox ε) (hp : Nearby (ε:ℝ) Q V) :
    ∃! F : ℝ → Triple3, Permanent Q V F :=
  Reaches.permanent (h.specialize hp) (h.specialize hp.neg) hp.ordinary hp.energy

/-- Interface for a computation on the exact triangle alone. -/
theorem exact_release (h : ∀ {D : Set ℝ} {F : ℝ → Triple3},
    MaximalFlight masses initial (Seven.velocities 0) D F →
      (∀ t ∈ Icc (0:ℝ) 72, t ∈ D ∧ Newton.Apart (F t) (1/2500)) ∧
        Newton.Burrau.Exit (F 72) (deriv F 72)) :
    ∃! F : ℝ → Triple3, Permanent initial 0 F := by
  have hr : Reaches initial 0 := fun H => h (by rwa [at_rest])
  exact hr.permanent (by rw [neg_zero];exact hr) Horizon.ordinary_seven
    (by rw [energy]; norm_num)

/-- Apply to the full three-dimensional box, without a premise that the
positions or velocities are planar, exactly known, or symmetric. -/
theorem robust {gs : List Newton.Panel} (h : Newton.Burrau.test gs = true)
    (hp : Newton.Family.Box9 (1/2^1300) Q initial)
    (hv : Newton.Family.Box9 (1/2^1300) V 0) :
    ∃! F : ℝ → Triple3, Permanent Q V F := by
  refine ReachesBox.permanent (test_reaches h) ⟨noise_small,?_,?_⟩
  · simpa only [Newton.Burrau.noise,Rat.cast_div,Rat.cast_one,Rat.cast_pow,
      Rat.cast_ofNat] using hp
  simpa only [Newton.Burrau.noise,Rat.cast_div,Rat.cast_one,Rat.cast_pow,
    Rat.cast_ofNat] using hv

/-- The exact release is contained in the box. -/
theorem permanent_orbit {gs : List Newton.Panel} (h : Newton.Burrau.test gs = true) :
    ∃! F : ℝ → Triple3, Permanent initial 0 F :=
  exact_release (fun H => Newton.Burrau.certified H h)

end Burrau

end ThreeBody.Space
