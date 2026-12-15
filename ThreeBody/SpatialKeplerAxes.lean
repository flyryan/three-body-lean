module

public import ThreeBody.SpatialKeplerTurn

/-! # Removing the mean anomaly from a perturbed Kepler frame -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Scattering
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R : ℝ} {n i : ℕ}

variable {W₀ : Type} [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀]
  {F G R₁ R₂ : ℝ → W₀} {θ ω ε : ℝ → ℝ} {A₀ B₀ : W₀}

/-- Subtract a time-dependent phase from a perturbed rotation. -/
lemma turn_cancel {F' G' : W₀}
    (hf : HasDerivAt F (ω t • G t + F') t)
    (hg : HasDerivAt G ((-ω t) • F t + G') t)
    (hz : HasDerivAt θ (ω t + ε t) t) :
    HasDerivAt (fun s => turn (F s) (G s) (-θ s))
      (turn F' G' (-θ t) - ε t • side (F t) (G t) (-θ t)) t := by
  convert! (hz.neg.cos.smul hf).add (hz.neg.sin.smul hg) using 1
  unfold turn side
  module

lemma side_cancel {F' G' : W₀}
    (hf : HasDerivAt F (ω t • G t + F') t)
    (hg : HasDerivAt G ((-ω t) • F t + G') t)
    (hz : HasDerivAt θ (ω t + ε t) t) :
    HasDerivAt (fun s => side (F s) (G s) (-θ s))
      (side F' G' (-θ t) + ε t • turn (F t) (G t) (-θ t)) t := by
  convert! (hz.neg.sin.neg.smul hf).add (hz.neg.cos.smul hg) using 1
  unfold turn side
  simp only [Pi.neg_apply]
  module

structure Oscillator (F G : ℝ → W₀) (ω : ℝ → ℝ) : Prop where
  first : Decay 0 F
  second : Decay 0 G
  perturbation : ∃ R₁ R₂ : ℝ → W₀, Decay 3 R₁ ∧ Decay 3 R₂ ∧
    ∀ᶠ t in atTop, HasDerivAt F (ω t • G t + R₁ t) t ∧
      HasDerivAt G ((-ω t) • F t + R₂ t) t

structure Axes (F G : ℝ → W₀) (θ : ℝ → ℝ) (A B : W₀) : Prop where
  first : Tracks 2 (fun t => turn (F t) (G t) (-θ t)) (fun _ => A)
  second : Tracks 2 (fun t => side (F t) (G t) (-θ t)) (fun _ => B)

theorem Oscillator.axes [CompleteSpace W₀]
    (h : Oscillator F G ω) (he : Decay 3 ε)
    (hz : ∀ᶠ t in atTop, HasDerivAt θ (ω t + ε t) t) :
    ∃ A B : W₀, Axes F G θ A B := by
  obtain ⟨R₁,R₂,h₁,h₂,hr⟩ := h.perturbation
  let u := fun t => -θ t
  obtain ⟨A,_,ha⟩ := integrate (n:=2) (by decide)
    (F:=fun t => turn (F t) (G t) (-θ t))
    (G:=fun t => turn (R₁ t) (R₂ t) (-θ t) - ε t • side (F t) (G t) (-θ t))
    (by filter_upwards [hr,hz] with t ht hθ; exact turn_cancel ht.1 ht.2 hθ)
    ((h₁.turn h₂ u).sub (he.smul (h.first.side h.second u)))
  obtain ⟨B,_,hb⟩ := integrate (n:=2) (by decide)
    (F:=fun t => side (F t) (G t) (-θ t))
    (G:=fun t => side (R₁ t) (R₂ t) (-θ t) + ε t • turn (F t) (G t) (-θ t))
    (by filter_upwards [hr,hz] with t ht hθ; exact side_cancel ht.1 ht.2 hθ)
    ((h₁.side h₂ u).add (he.smul (h.first.turn h.second u)))
  exact ⟨A,B,ha,hb⟩

end Tidal.Scattering

end ThreeBody.Space
