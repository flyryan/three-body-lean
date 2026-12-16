module

public import ThreeBody.SpaceFlyoutCoulombImpactOptimalFifteen
public import ThreeBody.SpaceFlyoutCoulombImpactSharpTilt

/-! # Comparing realized contacts using only algebraic data -/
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
namespace Fork
open Multipole
variable {x' y' d' : E} {P' : Triple3} {z₁ : Imprint}

namespace Actual
variable (j : Actual M e t x y d Q V D f) (k : Actual M e t x' y' d' Q' V' D' f')
include j k

lemma jet13 (hs : seven M e x y d=seven M e x' y' d')
    (ht : eighth M e x y d=eighth M e x' y' d') (hu : ninth M x y d=ninth M x' y' d') :
    Jet 13 (inertiaAt M f) t (inertiaAt M f') t := by
  have hh := k.measures
  rw [←hs,←ht,←hu] at hh
  exact (thirteen j.regular k.regular j.sight.toSite k.sight.toSite).mpr
    ⟨_,_,_,j.measures,hh⟩

lemma jet15 (h : Jet 13 (inertiaAt M f) t (inertiaAt M f') t) :
    Jet 15 (inertiaAt M f) t (inertiaAt M f') t ↔
      M.m₂=M.m₃ ∨ oddSlope x y d=oddSlope x' y' d' := by
  rw [h.slope_iff j.regular k.regular j.sight k.sight,j.place,j.rate,k.place,k.rate]

lemma jet16 (h : Jet 16 (inertiaAt M f) t (inertiaAt M f') t) :
    ⟪y,d⟫^2=⟪y',d'⟫^2 ∧ (M.m₂≠M.m₃ → ⟪x,d⟫=⟪x',d'⟫) := by
  rw [←j.rate,←k.rate,←j.place,←k.place]
  have hh := h.twin j.regular k.regular j.sight k.sight
  exact ⟨hh.speed_sq,hh.direction⟩

end Actual

lemma split_odd (M : Masses) (e : ℝ)
    (hx : 0<‖x‖) (hd : ‖d‖=1) (hw : ‖w‖=1)
    (hs : seven M e x y d=seven M e x y w)
    (ht : eighth M e x y d=eighth M e x y w) (hu : ninth M x y d=ninth M x y w)
    (hl : M.m₂=M.m₃ ∨ oddSlope x y d=oddSlope x y w)
    (hn : ⟪y,d⟫^2≠⟪y,w⟫^2 ∨ (M.m₂≠M.m₃ ∧ ⟪x,d⟫≠⟪x,w⟫)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Split 15 M e e t x y d x y w := by
  filter_upwards [actual M e hx y hd,actual M e hx y hw] with t h₁ h₂
  obtain ⟨_,_,_,_,j⟩ := h₁
  obtain ⟨_,_,_,_,k⟩ := h₂
  apply separate j k ((j.jet15 k (j.jet13 k hs ht hu)).mpr hl)
  intro h
  obtain ⟨hm,hq⟩ := j.jet16 k h
  exact hn.elim (· hm) fun ⟨h₃,h₄⟩ => h₄ (hq h₃)

end Fork

end Impact

end Tidal.LongRange

end ThreeBody.Space
