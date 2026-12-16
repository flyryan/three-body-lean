module

public import ThreeBody.SpaceFlyoutCoulombImpactAlternativesEnergy

/-! # Energy choices and orbit classes from one observation -/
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
open ContactSeries
open Inertia (marker)
namespace Alternatives

theorem common (H : MaximalFlight M Q V D f)
    (K : MaximalFlight M Q' V' D' f') (hs : s ∈ D) (ht : t ∈ D')
    (hb : lengthAt f s=0) (h : Jet 8 (inertiaAt M f) s (inertiaAt M f') t) :
    Compatible M (inertiaAt M f) s (M.energyOf Q' V') := by
  obtain ⟨P,Z,g,hr,hg⟩ := (h.mono (by decide : 4≤8)).relocate
    (Site.mk H.flight hs hb) K ht (recordAt H (regular_launch H) hs)
    (recordAt K (regular_launch K) ht)
  rw [hr.inertia] at h
  rw [hr.energy]
  exact (contact (hr.maximal K) ht hg).transfer h

/-- At order 8 there are at most two energy values, with no assumptions
about the other collision, its time or the candidate's angular momentum. -/
theorem at_eight (H : MaximalFlight M Q V D f)
    (K : MaximalFlight M Q' V' D' f') (hs : s ∈ D) (ht : t ∈ D')
    (hb : lengthAt f s=0) (h : Jet 8 (inertiaAt M f) s (inertiaAt M f') t) :
    M.energyOf Q' V'=M.energyOf Q V ∨
    M.energyOf Q' V'=sumAt M (inertiaAt M f) s-M.energyOf Q V :=
  (contact H hs hb).either (common H K hs ht hb h)

theorem collision (hb : lengthAt f t=0) : ¬Sundman.ordinary (f t) :=
  (labels_split f t).mpr (Or.inl hb)

lemma transfer_jet (h : Jet n p s q t) (k : Jet n p s p₁ τ) : Jet n q t p₁ τ :=
  fun i hi => (h i hi).symm.trans (k i hi)

theorem classes (H : MaximalFlight M Q V D f) (K : MaximalFlight M Q' V' D' f')
    {Q₀ V₀ : Triple3} {D₀ : Set ℝ} {f₀ : ℝ → Triple3}
    (L : MaximalFlight M Q₀ V₀ D₀ f₀)
    (hd : t ∈ D) (hd' : t ∈ D') (hd₀ : t ∈ D₀)
    (hb : lengthAt f t=0)
    (h : Jet 16 (inertiaAt M f) t (inertiaAt M f') t)
    (k : Jet 16 (inertiaAt M f) t (inertiaAt M f₀) t) :
    FixedOrbit M Q V Q' V' D D' f f' ∨
    FixedOrbit M Q V Q₀ V₀ D D₀ f f₀ ∨ FixedOrbit M Q' V' Q₀ V₀ D' D₀ f' f₀ := by
  have h₁ := h.mono (by decide : 8≤16)
  have h₂ := k.mono (by decide : 8≤16)
  rcases at_eight H K hd hd' hb h₁ with he|he
  · exact Or.inl ((sixteen_orbit H K he hd (collision hb)).mp ⟨hd',h⟩)
  rcases at_eight H L hd hd₀ hb h₂ with he'|he'
  · exact Or.inr (Or.inl ((sixteen_orbit H L he' hd (collision hb)).mp ⟨hd₀,k⟩))
  have hx : ¬Sundman.ordinary (f' t) := by
    have h₀ := (h.mono (by decide : 4≤16)).pulse (recordAt H (regular_launch H) hd)
      (recordAt K (regular_launch K) hd') (Site.mk H.flight hd hb).pulse
    exact fun ho => h₀.1.ne' (tendsto_nhds_unique h₀.2 (bounded_sensor K.flight hd' ho))
  exact Or.inr (Or.inr ((sixteen_orbit K L (he'.trans he.symm) hd' hx).mp
    ⟨hd₀,transfer_jet h k⟩))

end Alternatives

end Impact

end Tidal.LongRange

end ThreeBody.Space
