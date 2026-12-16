module

public import ThreeBody.SpaceFlyoutCoulombImpactSevenLimits
public import ThreeBody.SpaceFlyoutCoulombImpactSkewSense
public import ThreeBody.SpaceFlyoutCoulombImpactReconstruct

/-! # Nine observables at one binary epoch -/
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
open Shooting.Inclined (total angular_vector vector_eq)
open Drifting (outerSpin)
open Ejection.Cycle (labels masses)
open Inertia (Listed marker)
variable {N₁ N₂ : Masses} {h₀ a₁ a₂ δ₁ δ₂ : ℝ}
variable {θ₀ σ₀ σ₁ θ₁ γ₁ h₁ : ℝ}

open Ejection.Frame (send)
variable {O : E ≃ₗᵢ[ℝ] E} {z' : ℝ → Phase}
open Congruence.Transpose (swap)
open ThreeBody.Relabel (reverse)
variable {R : ℝ → ℝ → Prop}
local notation "rot" => Ejection.Cycle.next

def Inclination (z : Imprint) (b v : ℝ) (p : ℝ → ℝ) (t : ℝ) : Prop :=
  z.size=p t ∧ z.expansion=deriv p t/2 ∧
    Seventh t z.residue z.finite z.even z.odd z.stretch b v (sensor p)

def Nine (p : ℝ → ℝ) (s : ℝ) (q : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ (z : Imprint) (b v : ℝ), Inclination z b v p s ∧ Inclination z b v q t

lemma Inclination.transport {z : Imprint} (h : Inclination z b v p t) (he : p =ᶠ[𝓝 t] q) :
    Inclination z b v q t := by
  refine ⟨h.1.trans he.eq_of_nhds,?_,
    h.2.2.convert ((sensor_agrees he).filter_mono nhdsWithin_le_nhds)⟩
  rw [←he.deriv.eq_of_nhds,h.2.1]


lemma Inclination.eight {z : Imprint} (h : Inclination z b v p t) : Augmented z b p t :=
  ⟨h.1,h.2.1,h.2.2.toSixth⟩

lemma Sight.inclination (j : Sight M e D f t d) :
    ∃ z b v, Inclination z b v (inertiaAt M f) t :=
  ⟨⟨_,_,_,_,_,_,_⟩,_,_,rfl,rfl,j.seven_limits⟩

lemma Site.nine_germ (j : Site M e D f t) (he : inertiaAt M f =ᶠ[𝓝 t] q) :
    Nine (inertiaAt M f) t q t := by
  obtain ⟨d,h⟩ := j.sight
  obtain ⟨z,b,v,hz⟩ := h.inclination
  exact ⟨z,b,v,hz,hz.transport he⟩

lemma Nine.eight (h : Nine p s q t) : Eight p s q t := by
  obtain ⟨z,b,_,hp,hq⟩ := h
  exact ⟨z,b,hp.eight,hq.eight⟩

lemma Nine.rate (h : Nine (inertiaAt M f) s (inertiaAt N f') t)
    (j : Sight M e D f s d) (k : Sight N e' D' f' t w) :
    tideRate M (jacobi M f s) (deriv (jacobi M f) s) d =
      tideRate N (jacobi N f' t) (deriv (jacobi N f') t) w := by
  obtain ⟨z,b,v,hp,hq⟩ := h
  have h₁ := j.seven_limits.unique hp.2.2
  have h₂ := hq.2.2.unique k.seven_limits
  have hg := h₁.2.2.2.2.2.2.trans h₂.2.2.2.2.2.2
  rw [←h₁.1.trans h₂.1] at hg
  have h₃ : 0 < signature M := by
    have h₄ := gm_pos M
    have h₅ := binding_pos M
    rw [signature,firstCoeff]
    positivity
  exact mul_left_cancel₀ (by positivity : (45:ℝ)/7*signature M≠0) hg

end Impact

end Tidal.LongRange

end ThreeBody.Space
