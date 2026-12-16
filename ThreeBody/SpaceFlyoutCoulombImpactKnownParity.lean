module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownStill
public import ThreeBody.SpaceFlyoutCoulombImpactKnownSharp
public import ThreeBody.SpaceFlyoutCoulombImpactProgPhysical
public import ThreeBody.SpaceFlyoutCoulombImpactProgStationary

/-! # Ties through order nineteen force all odd rows to vanish -/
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

/-- Formal parity of the observed graph at a specified time. -/
def EvenRows (p : ℝ → ℝ) (s : ℝ) : Prop :=
  ∀ n : ℕ, n%2=1 → term (chart p s) n=0

lemma even_available (H : MaximalFlight M Q V D f)
    (hs : s∈D) (hb : lengthAt f s=0) (hl : 0<ℓ) (hk : ℓ^3=9*gm M/2) :
    ∃ i, Reads M ‖jacobi M f s‖ ℓ (M.energyOf Q V) (inertiaAt M f) s i ∧
      (i.p=0 → i.y=0 → EvenRows (inertiaAt M f) s) := by
  obtain ⟨_,j⟩ := (Site.mk H.flight hs hb).sight
  obtain ⟨hi,hu,he,_,hr⟩ := Lift.recover j H hl hk
  refine ⟨_,⟨hi,hu,he,hr⟩,?_⟩
  intro hp hy n hn
  rw [←Program.physical j hk H (regular_launch H) rfl le_rfl]
  exact Program.stationary hp hy le_rfl hn

theorem paired_odd (H : MaximalFlight M Q V D f)
    (K : MaximalFlight M Q' V' D' f') (hs : s∈D) (ht : t∈D')
    (hb : lengthAt f s=0)
    (h : Jet 19 (inertiaAt M f) s (inertiaAt M f') t) (he : M.energyOf Q V≠M.energyOf Q' V') :
    EvenRows (inertiaAt M f) s ∧ EvenRows (inertiaAt M f') t := by
  obtain ⟨_,_,g,hr,hg⟩ := (h.mono (by decide : 4≤19)).relocate
    (Site.mk H.flight hs hb) K ht (recordAt H (regular_launch H) hs)
    (recordAt K (regular_launch K) ht)
  obtain ⟨_,hL,cL⟩ := positive_cube (show 0<9*gm M/2 by have := gm_pos M; positivity)
  rw [hr.inertia] at h ⊢
  rw [hr.energy] at he
  obtain ⟨i,hi,h₀⟩ := even_available H hs hb hL cL
  obtain ⟨j,hj,h₁⟩ := even_available (hr.maximal K) ht hg hL cL
  have hne : Lift.energy i≠Lift.energy j := by rwa [hi.energy,hj.energy]
  have hc : ∀ n≤19, i.coefficient n=j.coefficient n := by
    intro n hn
    have hk : n≤20 := by omega
    rw [←hi.exact_row _ hk,←hj.exact_row _ hk]
    exact (term_jet _ _ _ _ _).mp h n hn
  have hm := matching hi.possible hj.possible hi.scale hj.scale
    (fun n hn => hc n (by omega))
  obtain ⟨hp,hy,hp₁,hy₁⟩ := hm.still hne (hc 12 (by decide)) (hc 14 (by decide))
    (hc 15 (by decide)) (hc 16 (by decide)) (hc 17 (by decide)) (hc 18 (by decide)) (hc 19 le_rfl)
  exact ⟨h₀ hp hy,h₁ hp₁ hy₁⟩

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
