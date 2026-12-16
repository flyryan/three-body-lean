module

public import ThreeBody.SpaceFlyoutCoulombImpactSkewMotion

/-! # When the fifteenth order can still hide an ambiguity -/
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

def RadialVector (x y : E) : Prop := ∃ r : ℝ, y=r • x

/-- The only two possible obstructions to a fifteenth-order determination. -/
def LastTie (M : Masses) (x y d : E) : Prop :=
  (M.m₂=M.m₃ ∧ ⟪x,d⟫=0 ∧ ¬RadialVector x y) ∨
  (M.m₂≠M.m₃ ∧ Nodal x d ∧ oddSlope x y d=0)

lemma Matches.perp_radial (h : Matches (inertiaAt M f) s (inertiaAt M f') t)
    (j : Sight M e D f s d) (k : Sight M e D' f' t w)
    (hz : ⟪jacobi M f s,d⟫=0) (ha : RadialVector (jacobi M f s) (deriv (jacobi M f) s)) :
    Picture M f f' s t d w := by
  have hg := (h.fixed j k).1
  have hn : ⟪jacobi M f' t,w⟫=0 := by nlinarith [h.projection_sq j k]
  refine ⟨hg.nx,hg.ny,j.unit.trans k.unit.symm,hg.xy,hz.trans hn.symm,?_⟩
  obtain ⟨r,hr⟩ := ha
  obtain ⟨O,hx,hy⟩ := fit_two hg.nx hg.ny hg.xy
  rw [←hy,hr,map_smul,hx,real_inner_smul_left,real_inner_smul_left,hz,hn]

lemma Jet.last_picture (h : Jet 15 (inertiaAt M f) τ (inertiaAt M f') τ)
    (a : RecordAt (inertiaAt M f) τ) (b : RecordAt (inertiaAt M f') τ)
    (j : Sight M e D f τ d) (k : Sight M e D' f' τ w)
    (ht : ¬LastTie M (jacobi M f τ) (deriv (jacobi M f) τ) d) :
    Picture M f f' τ τ d w ∨
      (M.m₂=M.m₃ ∧ Picture M f f' τ τ d (-w)) := by
  have h₁ := h.mono (by decide : 13≤15)
  have hs := (h₁.slope_iff a b j k).mp h
  have hh := h₁.nine a b j.toSite k.toSite
  by_cases hz : ⟪jacobi M f τ,d⟫=0
  · left
    rcases hs with hm|hs
    · exact hh.eight.seven.perp_radial j k hz (of_not_not fun hn => ht (.inl ⟨hm,hz,hn⟩))
    exact hh.perpendicular j k hz hs
  rcases hh.inclined j k hz with hg|⟨hn,hg⟩
  · exact .inl hg
  refine .inr ⟨?_,hg⟩
  by_contra hm
  have ha := hs.resolve_left hm
  have hb := oddSlope_transpose hg
  rw [oddSlope_neg,←ha] at hb
  exact ht (.inr ⟨hm,hn.resolve_left hm,by linarith only [hb]⟩)

end Impact

end Tidal.LongRange

end ThreeBody.Space
