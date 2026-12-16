module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownMovingBoxes
public import ThreeBody.SpaceFlyoutCoulombImpactKnownEnergy

/-! # Nineteen-order ties force both projections of velocity to vanish -/
@[expose] public section
noncomputable section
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

/-- A reflected-energy ambiguity can persist through nineteen only
if both velocity components represented in the contact plane vanish. -/
theorem Frame.still {d₀ : Frame} (j : d₀.Valid)
    (h12 : (d₀.atSign 1).c12=(d₀.atSign (-1)).c12)
    (h14 : (d₀.atSign 1).c14=(d₀.atSign (-1)).c14)
    (h15 : (d₀.atSign 1).c15=(d₀.atSign (-1)).c15)
    (h16 : (d₀.atSign 1).c16=(d₀.atSign (-1)).c16)
    (h17 : (d₀.atSign 1).c17=(d₀.atSign (-1)).c17)
    (h18 : (d₀.atSign 1).c18=(d₀.atSign (-1)).c18)
    (h19 : (d₀.atSign 1).c19=(d₀.atSign (-1)).c19) :
    d₀.p=0 ∧ d₀.q=0 := by
  by_contra hm
  obtain ⟨_,_,_,_,hc,ha,ht,hd⟩ := Narrow.Moving.locate j
    (Frame.vanishes12 j h12) (Frame.vanishes14 j h14) (Frame.vanishes15 j h15)
    (Frame.vanishes16 j h16) (Frame.vanishes17 j h17) (Frame.vanishes18 j h18)
    (Frame.vanishes19 j h19) (not_and_or.mp hm)
  exact Narrow.Moving.box1 (Narrow.Moving.survives hc)
    (Band.domain ha.1 (ha.2.trans (by norm_num [Band.unit])))
    (Band.domain ht.1 (ht.2.trans (by norm_num [Band.unit])))
    (Band.domain hd.1 (hd.2.trans (by norm_num [Band.unit])))

variable {i j : Data}

theorem Reflected.still (z₀ : Reflected i j)
    (h₁₂ : i.c12=j.c12) (h₁₄ : i.c14=j.c14) (h₁₅ : i.c15=j.c15)
    (h₁₆ : i.c16=j.c16) (h₁₇ : i.c17=j.c17) (h₁₈ : i.c18=j.c18)
    (h₁₉ : i.c19=j.c19) : i.p=0 ∧ i.y=0 ∧ j.p=0 ∧ j.y=0 := by
  have h : (encode i j).p=0 ∧ (encode i j).q=0 := by
    apply Frame.still z₀.valid <;> rw [z₀.read_positive,z₀.read_negative] <;> assumption
  change i.p=0 ∧ hidden i j=0 at h
  have he := z₀.first_y
  have he' := z₀.second_y
  rw [h.1,h.2] at he he'
  exact ⟨h.1,by linarith only [he],z₀.slope.symm.trans h.1,by linarith only [he']⟩

lemma Match.still (z₀ : Match i j) (he : Lift.energy i≠Lift.energy j)
    (h₁₂ : i.c12=j.c12) (h₁₄ : i.c14=j.c14) (h₁₅ : i.c15=j.c15)
    (h₁₆ : i.c16=j.c16) (h₁₇ : i.c17=j.c17) (h₁₈ : i.c18=j.c18)
    (h₁₉ : i.c19=j.c19) : i.p=0 ∧ i.y=0 ∧ j.p=0 ∧ j.y=0 := by
  rcases z₀.either with h|h|h
  · exact (he h).elim
  · exact h.still h₁₂ h₁₄ h₁₅ h₁₆ h₁₇ h₁₈ h₁₉
  obtain ⟨ha,hb,hc,hd⟩ := h.still h₁₂.symm h₁₄.symm h₁₅.symm h₁₆.symm h₁₇.symm h₁₈.symm h₁₉.symm
  exact ⟨hc,hd,ha,hb⟩

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
