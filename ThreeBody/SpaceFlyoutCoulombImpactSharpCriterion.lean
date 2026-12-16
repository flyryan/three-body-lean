module

public import ThreeBody.SpaceFlyoutCoulombImpactNodalTie

/-! # Necessary and sufficient conditions for the sixteenth order to be needed -/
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

lemma same_size (hh : History M D D' f f') (ht : t ∈ D) :
    inertiaAt M f t=inertiaAt M f' t := by
  have hl := hh.2.2 t ht
  simp only [lengths,Prod.mk.injEq] at hl
  simp only [inertiaAt,Masses.spread,Masses.relative,real_inner_self_eq_norm_sq]
  rw [hl.1,hl.2.1,norm_sub_rev (f t).2.2 (f t).1,norm_sub_rev (f' t).2.2 (f' t).1,hl.2.2]

lemma need_last (hs : Split 15 M e e t x y d x' y' d') : LastTie M x y d := by
  obtain ⟨Q,V,D,f,Q',V',D',f',j,k,hi,_,hf⟩ := hs
  by_contra hn
  have hc : Sight M (M.energyOf Q V) D f t d := j.total.symm ▸ j.sight
  obtain ⟨_,_,g,hr,_,hh⟩ := from_fifteen j.maximal k.maximal j.ordinary k.ordinary
    (k.total.trans j.total.symm) hc k.sight.here (by rw [j.place,j.rate];exact hn) hi
  obtain ⟨u,hu,_,hx⟩ := hf.exists
  rw [hr.inertia] at hx
  exact hx (same_size hh hu)

/-- A failure of uniqueness at order fifteen can always be witnessed
by changing only the ray of approach. The witnesses start in ordinary
configurations and the specified contact is the first for each. -/
theorem final_tie (M : Masses) (e : ℝ) (hx : 0<‖x‖) (hd : ‖d‖=1) (y : E) :
    LastTie M x y d ↔ ∃ w, ∀ᶠ t in 𝓝[>] (0:ℝ), Split 15 M e e t x y d x y w := by
  constructor
  · rintro (⟨hm,hz,hy⟩|⟨hm,hz,hs⟩)
    · obtain ⟨w,hw,h₁,h₂⟩ := another_normal hx hy d
      exact ⟨w,perpendicular_split M e hx hd hw hz h₁ hm h₂⟩
    exact ⟨-d,nodal_split M e hx hd hm hz hs⟩
  rintro ⟨_,ha⟩
  obtain ⟨_,h⟩ := ha.exists
  exact need_last h

end Fork

end Impact

end Tidal.LongRange

end ThreeBody.Space
