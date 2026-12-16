module

public import ThreeBody.SpaceFlyoutCoulombImpactUnits

/-! # Two local scalars determine the individual masses without knowing the total -/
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
lemma compatible.matched (hr : compatible M.G N.G r)
    (H : MaximalFlight M Q V D f) (H' : MaximalFlight N Q' V' D' f')
    (hs : s ∈ D) (hs' : s ∈ D') (h : inertiaAt M f =ᶠ[𝓝 s] inertiaAt N f')
    (hm : Ordered M a b c) (hn : Ordered N (r*a) (r*b) (r*c))
    (ha : Excluded M f s a) (hb : Excluded N f' s (r*a)) :
    18*M.energyOf Q V*inertiaAt M f s+spinSquare M Q V =
      18*N.energyOf Q' V'*inertiaAt M f s+spinSquare N Q' V' := by
  have j := at_slot H hs ha hm.encode
  have k := (at_slot H' hs' hb hn.encode).transport h.symm
  have he := (j.compare k).2
  rw [prediction,prediction,hr.marker_eq hm hn] at he
  linarith only [he]

theorem two_systems (H : MaximalFlight M Q V D f) (H' : MaximalFlight N Q' V' D' f')
    (hs : s ∈ D) (ht : t ∈ D) (hs' : s ∈ D') (ht' : t ∈ D')
    (h₁ : inertiaAt M f =ᶠ[𝓝 s] inertiaAt N f') (h₂ : inertiaAt M f =ᶠ[𝓝 t] inertiaAt N f')
    (ha : Excluded M f s a) (hb : Excluded M f t b) (hne : a≠b)
    (hd : deriv (inertiaAt M f) s ≠ 0) (hr : compatible M.G N.G r) :
    (∃ c, VisitsTwo M f s t a b c ∧ VisitsTwo N f' s t (r*a) (r*b) (r*c)) ∧
    (inertiaAt M f s ≠ inertiaAt M f t →
       M.energyOf Q V=N.energyOf Q' V' ∧ spinSquare M Q V=spinSquare N Q' V') := by
  obtain ⟨η,_,ω,hk,j⟩ := actual_fit H hs ha
  obtain ⟨β,_,hℓ,k⟩ := get_sample H ht hb
  have hn := (j.sample.pulse.distinct H hs ht k.pulse ha hb).mpr hne
  obtain ⟨c,hc⟩ := slots_order hk hℓ hn
  have hS : Mixed (inertiaAt M f) s t η β ω := ⟨⟨_,_,_,j⟩,k.pulse,hd,hn⟩
  obtain ⟨hc',ha',hb'⟩ := (hS.transport h₁ h₂).exact H' hs' ht' ((calibrate hc hk hℓ).scale hr)
  refine ⟨⟨c,⟨hc,ha,hb⟩,hc',ha',hb'⟩,fun hx => ?_⟩
  have hsa := hr.matched H H' hs hs' h₁ hc hc' ha ha'
  have htb := hr.matched H H' ht ht' h₂ hc.rot hc'.rot hb hb'
  have he : M.energyOf Q V=N.energyOf Q' V' := by
    apply sub_eq_zero.mp
    apply mul_right_cancel₀ (sub_ne_zero.mpr hx)
    linarith only [hsa,htb]
  rw [he] at hsa
  exact ⟨he,add_left_cancel hsa⟩

/-- The hypotheses involve two true contacts only on the first flight.
Neither a mass sum nor a nonzero slope at the second contact is required. -/
theorem two_masses (H : MaximalFlight M Q V D f) (H' : MaximalFlight N Q' V' D' f')
    (hs : s ∈ D) (ht : t ∈ D) (hs' : s ∈ D') (ht' : t ∈ D')
    (h₁ : inertiaAt M f =ᶠ[𝓝 s] inertiaAt N f') (h₂ : inertiaAt M f =ᶠ[𝓝 t] inertiaAt N f')
    (ha : Excluded M f s a) (hb : Excluded M f t b) (hne : a≠b)
    (hd : deriv (inertiaAt M f) s ≠ 0) (hg : M.G=N.G) :
    (∃ c, VisitsTwo M f s t a b c ∧ VisitsTwo N f' s t a b c) ∧
    (inertiaAt M f s ≠ inertiaAt M f t →
       M.energyOf Q V=N.energyOf Q' V' ∧ spinSquare M Q V=spinSquare N Q' V') := by
  have hr : compatible M.G N.G 1 := ⟨zero_lt_one,by rw [hg,one_pow,mul_one]⟩
  simpa only [one_mul] using two_systems H H' hs ht hs' ht' h₁ h₂ ha hb hne hd hr

end Impact

end Tidal.LongRange

end ThreeBody.Space
