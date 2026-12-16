module

public import ThreeBody.SpaceFlyoutCoulombImpactSkewSense

/-! # A complete inverse from scalar measurements at arbitrarily late encounters -/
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

lemma Eight.straight (h : Eight (inertiaAt M f) s (inertiaAt M f') t)
    (j : Sight M e D f s d) (k : Sight M e D' f' t w)
    (hj : Directed M f s d a) (hk : Directed M f' t w b) (hm : M.m₂ ≠ M.m₃) :
    a=b := by
  have he := h.projection j k hm (hj.off_node j)
  rw [hj.projection j.unit,hk.projection k.unit,(h.seven.fixed j k).1.nx] at he
  exact mul_right_cancel₀ k.radius_pos.ne' he

lemma Eight.not_crossed (h : Eight (inertiaAt M f) s (inertiaAt M f') t)
    (j : Sight M e D f s d) (k : Sight M e D' f' t w) (hm : M.m₂ ≠ M.m₃) :
    ¬Crossed M f f' s t d w := by
  rintro (⟨h₁,h₂⟩|⟨h₁,h₂⟩) <;> have hx := h.straight j k h₁ h₂ hm <;> norm_num at hx

/-- The numerical entries are local in physical time. The observation dates
can be different and there need not be a common enumeration of the contacts.
Only the true motion is assumed to have an escaping spectator. -/
theorem FrequentlyEight.reconstruct (h : FrequentlyEight M N f f' D' R)
    (H : MaximalFlight M Q V D f) (H' : MaximalFlight N Q' V' D' f')
    (ho : Outcome D f) (hg : M.G=N.G) :
    Reconstruction M N Q' V' D D' f f' R := by
  obtain ⟨P,Z,g,hg',hj⟩ := h.retain.order H H' ho hg
  obtain ⟨z,⟨hr,he⟩,_,hh⟩ := (hj.inspect H (hg'.maximal H') ho).exists
  apply hg'.reconstruct H' hr
  apply hh.resolve_right
  rintro ⟨hm,_,d,w,j,k,hc⟩
  rw [hg'.inertia] at he
  exact he.not_crossed j k hm hc

theorem FrequentlyEight.record (H : MaximalFlight M Q V D f) (ho : Outcome D f)
    (hc : Contacts f) (ht : ∀ᶠ t in atTop, t∈D')
    (he : inertiaAt M f =ᶠ[atTop] inertiaAt N f') :
    FrequentlyEight M N f f' D' Eq := by
  apply frequently_atTop.mpr
  intro z
  obtain ⟨t,hz,hu,hv,hw,hx⟩ := (hc.and_eventually
    ((Average.apart ho).and (ht.and ((near_late he).and
      (eventually_ge_atTop (max z.1 z.2)))))).exists
  exact ⟨(t,t),⟨(le_max_left _ _).trans hx,(le_max_right _ _).trans hx⟩,
    rfl,hz,hv,(Site.mk H.flight hu.1 hz).eight_germ hw⟩

theorem from_scalar_tail (H : MaximalFlight M Q V D f) (H' : MaximalFlight N Q' V' D' f')
    (ho : Outcome D f) (hc : Contacts f) (hg : M.G=N.G)
    (ht : ∀ᶠ t in atTop, t∈D') (he : inertiaAt M f =ᶠ[atTop] inertiaAt N f') :
    ∃ P Z g, Renamed N Q' V' f' M P Z g ∧ MaximalFlight M P Z D' g ∧ History M D D' f g :=
  ((FrequentlyEight.record H ho hc ht he).reconstruct H H' ho hg).history

end Impact

end Tidal.LongRange

end ThreeBody.Space
