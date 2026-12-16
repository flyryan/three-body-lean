module

public import ThreeBody.SpaceFlyoutCoulombImpactJointFate

/-! # Mass and angle recovery from separated local observations -/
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

open Ejection (radialSpeed weight)
variable {z₁ z₂ : ℝ}

variable {R : ℝ → ℝ → Prop}
local notation "rot" => Ejection.Cycle.next

/-- Neither approaching pair has to be balanced. -/
lemma repeated_inverse (j : Sight M (M.energyOf Q V) D f s d)
    (k : Sight N (N.energyOf Q' V') D' f' t y)
    (hj : aspect (jacobi M f s) d=2 ∨ aspect (jacobi M f s) d= -1)
    (hk : aspect (jacobi N f' t) y=2 ∨ aspect (jacobi N f' t) y= -1)
    (hs : Single (inertiaAt M f) s (signature M) (M.energyOf Q V)
      (internal M (M.energyOf Q V) f s) (√(marker M)) (spinSquare M Q V))
    (H : MaximalFlight M Q V D f) (H' : MaximalFlight N Q' V' D' f')
    (hw : Matches (inertiaAt M f) s (inertiaAt N f') t) (hr : compatible M.G N.G r) :
    ScaleMatch M N r ∧ aspect (jacobi M f s) d=aspect (jacobi N f' t) y := by
  have h₁ := j.fingerprint H
  have h₂ := hw.symm.fingerprint (k.fingerprint H')
  obtain ⟨hh,_,_,he⟩ := h₁.resolve h₂ hs.2.1 (sq_nonneg _) (Or.inl hs.2.2)
  obtain ⟨ha,hb⟩ := contrast_extreme hj hk he
  exact ⟨h₁.aligned h₂ hs.2.1 ha hb hh hr,ha⟩

/-- At arbitrarily late shared observations the physical contact geometry
and the masses agree up to scaling. -/
theorem Joint.sites (h : Joint M N f f' D' R) (H : MaximalFlight M Q V D f)
    (H' : MaximalFlight N Q' V' D' f') (ho : Outcome D f) (hr : compatible M.G N.G r) :
    ∃ᶠ z : ℝ × ℝ in atTop, R z.1 z.2 ∧
      Matches (inertiaAt M f) z.1 (inertiaAt N f') z.2 ∧ ScaleMatch M N r ∧
      ∃ d y : E, Sight M (M.energyOf Q V) D f z.1 d ∧ Sight N (N.energyOf Q' V') D' f' z.2 y ∧
        (aspect (jacobi M f z.1) d=2 ∨ aspect (jacobi M f z.1) d= -1) ∧
        aspect (jacobi M f z.1) d=aspect (jacobi N f' z.2) y := by
  have ho' := (h.fate H H' ho).2.2
  obtain ⟨d,a,ha,he⟩ := eventually_aspect H ho h.left
  obtain ⟨y,b,hb,hg⟩ := eventually_aspect H' ho' h.right
  apply (h.and_eventually ((first_time.eventually (he.and (late H ho))).and
    (second_time.eventually hg))).mono
  rintro z ⟨⟨hz,hs,_,hw,ht⟩,⟨hu,hl⟩,hv⟩
  obtain ⟨j,hj⟩ := hu hs
  obtain ⟨k,hk⟩ := hv ht
  have hx : aspect (jacobi M f z.1) d=2 ∨ aspect (jacobi M f z.1) d= -1 := by
    rw [hj]; exact ha.imp_right And.right
  have hy : aspect (jacobi N f' z.2) y=2 ∨ aspect (jacobi N f' z.2) y= -1 := by
    rw [hk]; exact hb.imp_right And.right
  obtain ⟨hm,hm'⟩ := repeated_inverse j k hx hy (hl hs) H H' hw hr
  exact ⟨hz,hw,hm,d,y,j,k,hx,hm'⟩

theorem Joint.exact (h : Joint M N f f' D' R) (H : MaximalFlight M Q V D f)
    (H' : MaximalFlight N Q' V' D' f') (ho : Outcome D f) (hr : compatible M.G N.G r) :
    N.energyOf Q' V'=M.energyOf Q V ∧ spinSquare N Q' V'=spinSquare M Q V ∧
    Outcome D' f' ∧ ScaleMatch M N r := by
  obtain ⟨he,hj,hf⟩ := h.fate H H' ho
  obtain ⟨_,_,_,hm,_⟩ := (h.sites H H' ho hr).exists
  exact ⟨he,hj,hf,hm⟩

end Impact

end Tidal.LongRange

end ThreeBody.Space
