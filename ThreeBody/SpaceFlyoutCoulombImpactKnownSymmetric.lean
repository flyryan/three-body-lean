module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownMirror

/-! # Global reflection symmetry across every binary -/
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

/-- Symmetry about the observation date includes the maximal lifetime.
No arbitrary extension beyond a finite endpoint is used. -/
def SymmetricTrace (D : Set ℝ) (p : ℝ → ℝ) (s : ℝ) : Prop :=
  ∀ t∈D, 2*s-t∈D ∧ p t=p (2*s-t)

lemma even_lifetime (H : MaximalFlight M Q V D f) (hs : s∈D)
    (he : EvenRows (inertiaAt M f) s) : SymmetricTrace D (inertiaAt M f) s := by
  let g : ℝ → ℝ := fun u => 2*s-u
  have hc : Continuous g := continuous_const.sub continuous_id
  have hi : D ⊆ g ⁻¹' D := by
    apply H.flight.interval.subset_of_closure_inter_subset (H.flight.isOpen.preimage hc)
      ⟨s,hs,by change 2*s-s∈D; rwa [show 2*s-s=s by ring]⟩
    rintro u ⟨hu,hd⟩
    change g u∈D
    by_contra hn
    have hu' : g u ∈ _root_.closure D :=
      (closure_minimal (preimage_mono subset_closure) (isClosed_closure.preimage hc)) hu
    have : NeBot (𝓝[g ⁻¹' D] u) := mem_closure_iff_nhdsWithin_neBot.mp hu
    have hh : inertiaAt M f ∘ g =ᶠ[𝓝[g ⁻¹' D] u] inertiaAt M f := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (H.flight.isOpen.mem_nhds hd)] with v hv hdv
      exact (even_overlap H hs he hdv hv).symm
    have ht : Tendsto g (𝓝[g ⁻¹' D] u) (𝓝[D] (g u)) :=
      hc.continuousAt.continuousWithinAt.tendsto_nhdsWithin (mapsTo_preimage _ _)
    have hz := tendsto_nhds_unique (((Signal.boundary_limit H hu' hn).comp ht).congr' hh)
      (Signal.inside_limit H hd).continuousWithinAt
    exact (H.flight.laws u hd).apart.ne hz
  exact fun t ht => ⟨hi ht,even_overlap H hs he ht (hi ht)⟩

lemma SymmetricTrace.even (he : SymmetricTrace D p s) (hs : s∈D)
    (ho : IsOpen D) : EvenRows p s := by
  have hi : chart p s =ᶠ[𝓝 0] (fun u => chart p s (-u)) := by
    filter_upwards [(cube_near s).eventually (ho.eventually_mem hs)] with u hu
    change p (s+u^3)=p (s+(-u)^3)
    rw [(he (s+u^3) hu).2,show 2*s-(s+u^3)=s+(-u)^3 by ring]
  intro n hn
  have hh := hi.iteratedDeriv_eq n
  rw [iteratedDeriv_comp_neg,neg_zero,(Nat.odd_iff.mpr hn).neg_pow,one_pow,
      neg_smul,one_smul] at hh
  unfold term
  rw [show iteratedDeriv n (chart p s) 0=0 by linarith only [hh],zero_div]

theorem symmetric_iff (H : MaximalFlight M Q V D f) (hs : s∈D) :
    SymmetricTrace D (inertiaAt M f) s ↔ EvenRows (inertiaAt M f) s :=
  ⟨fun h => h.even hs H.flight.isOpen,even_lifetime H hs⟩

/-- A single failure of time reflection, even away from the collision,
rules out every competing orbit agreeing through nineteen. -/
theorem asymmetry (H : MaximalFlight M Q V D f)
    (ht : t∈D) (hb : ¬Sundman.ordinary (f t))
    (ho : ¬SymmetricTrace D (inertiaAt M f) t) :
    Alternatives.Identifies 19 M Q V D f t :=
  nineteen_orbit H ht hb (fun h => ho (even_lifetime H ht h))

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
