module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownEnough

/-! # A root exists throughout the intermediate mass band. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Flyout (innerMass outerMass inner_pos outer_pos)
open BoundedPair (binding binding_pos)
open RadialPhase (instant pairing)
open Detection (rho innerRadius outerRadius positive_gravity)
namespace Impact
variable {u h τ κ μ α β σ γ₀ η δ ι ω ε c₀ a₀ c₁ α₀ α₁ β₀ β₁ : ℝ}
  {q p q₁ p₁ ψ ρ ν ψ₁ F G φ : ℝ → ℝ}
  {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {Q' V' : Triple3} {z : ℝ → Phase}
variable {c₂ c₃ s₀ s₁ s₂ s₃ ξ ζ χ η₀ : ℝ}
open Flyout (left right)
open Multipole
namespace ContactSeries
namespace Resolution

namespace Locator

def lowEnd : Band := ⟨2392537302040,2392537302041⟩
def highEnd : Band := ⟨2645864781080,2645864781081⟩
def strip : Band := ⟨2392537302040,2645864781081⟩

theorem lower_sign :
    (bdet splitBand lowEnd).above = true ∧ (bScale splitBand slowBand lowEnd).below = true := by
  decide +kernel

theorem upper_sign :
    (bdet splitBand highEnd).above = true ∧ (bScale splitBand slowBand highEnd).above = true := by
  decide +kernel

theorem available : enough splitBand slowBand strip = true := by
  decide +kernel

lemma interval (h : t ∈ Icc (85/10000:ℝ) (94/10000)) : strip.contains t := by
  norm_num [strip,Band.contains,Band.unit]
  constructor <;> linarith only [h.1,h.2]

lemma scale_continuous {k : ℝ} (hk : 0<k) :
    ContinuousOn (scaleError k r) (Icc (85/10000:ℝ) (94/10000)) := by
  have hd : ∀ t ∈ Icc (85/10000:ℝ) (94/10000), det k t≠0 := by
    intro t ht
    exact (det_pos (by linarith only [ht.1]) (by linarith only [ht.2]) hk).ne'
  have he : ContinuousOn (fun t => det k t) (Icc (85/10000:ℝ) (94/10000)) := by
    unfold det
    fun_prop
  have hf : ContinuousOn (meanSq k r) (Icc (85/10000:ℝ) (94/10000)) :=
    ContinuousOn.div (by unfold large; fun_prop) he hd
  have hg : ContinuousOn (quotient k r) (Icc (85/10000:ℝ) (94/10000)) :=
    ContinuousOn.div (by unfold small; fun_prop) he hd
  unfold scaleError
  fun_prop

theorem witness {k : ℝ} (hp : 0<k) (hk : splitBand.contains k) (hr : slowBand.contains r) :
    ∃ t ∈ Icc (85/10000:ℝ) (94/10000), Room k r t := by
  have hl : lowEnd.contains (85/10000) := by norm_num [lowEnd,Band.contains,Band.unit]
  have hu : highEnd.contains (94/10000) := by norm_num [highEnd,Band.contains,Band.unit]
  have ha := below (near_scale hk hr hl (of_decide_eq_true lower_sign.1)) lower_sign.2
  have hb := above (near_scale hk hr hu (of_decide_eq_true upper_sign.1)) upper_sign.2
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (by norm_num) (scale_continuous hp)
    (show (0:ℝ) ∈ Icc (scaleError k r (85/10000)) (scaleError k r (94/10000)) from
      ⟨ha.le,hb.le⟩)
  exact ⟨t,ht,room_of_checks hk hr (interval ht) (by linarith only [ht.1])
    (by linarith only [ht.2]) he available⟩

end Locator

end Resolution
end ContactSeries
end Impact

end Tidal.LongRange

end ThreeBody.Space
