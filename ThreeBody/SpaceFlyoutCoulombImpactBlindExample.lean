module

public import ThreeBody.SpaceFlyoutCoulombImpactExtreme

/-! # A single moving collision with unknown total mass and unrestricted competition -/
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


/-- A single sufficiently late observed collision of an escaping equal pair
identifies the masses and two scalar invariants without observing its labels. -/
theorem late_twins (H : MaximalFlight M Q V D f) (ho : Outcome D f)
    (hc : Contacts f) (hm : M.m₂=M.m₃) :
    ∀ᶠ t in atTop, lengthAt f t=0 →
      ∀ {N : Masses} {P Z : Triple3} {I : Set ℝ} {g : ℝ → Triple3},
        MaximalFlight N P Z I g → t ∈ I → N.G=M.G →
        inertiaAt M f =ᶠ[𝓝 t] inertiaAt N g →
        N.energyOf P Z=M.energyOf Q V ∧ spinSquare N P Z=spinSquare M Q V ∧
        Excluded N g t M.m₁ ∧ ∃ K, Listed N K ∧ Echo.SamePair M K := by
  filter_upwards [recurrent_rigid H ho hc hm] with t ht
  intro hz N P Z I g H' hi hg hp
  obtain ⟨_,j⟩ := ht hz
  obtain ⟨he,hj,hexc,K,hK,hp,_⟩ := j.identify H' hi hp hg
  exact ⟨he,hj,hexc,K,hK,hp⟩

open Endpoint.LimitCase

def UnknownTest (p : ℝ → ℝ) (t : ℝ) :=
  ∀ {N : Masses} {Q V : Triple3} {D : Set ℝ} {g : ℝ → Triple3},
    MaximalFlight N Q V D g → t ∈ D → p =ᶠ[𝓝 t] inertiaAt N g →
      N.energyOf Q V= -(35/176) ∧ spinSquare N Q V=0 ∧
      (N.G=245/968 → N.m₁=1 ∧ N.m₂=1 ∧ N.m₃=1)

/-- Arbitrarily late single observations. In addition to the labels, even
the total mass and the existence of an escaping pair are unknown to the
competing system. No time series far from the measured collision is used. -/
theorem blind_example :
    ∃ D f, MaximalFlight system positions velocities D f ∧ Outcome D f ∧ Contacts f ∧
      ∃ᶠ t in atTop, t∈D ∧ (f t).2.1=(f t).2.2 ∧ UnknownTest (inertiaAt system f) t := by
  obtain ⟨D,f,H,ho,hc,_⟩ := Echo.exact_contact
  obtain ⟨T,_,_,hD,_⟩ := ho.1
  refine ⟨D,f,H,ho,hc,?_⟩
  apply ((show ∃ᶠ t in atTop, lengthAt f t=0 from hc).and_eventually
    ((eventually_ge_atTop T).and (recurrent_rigid H ho hc rfl))).mono
  rintro t ⟨hz,ht,hl⟩
  have j := Site.mk H.flight (hD ht) hz
  obtain ⟨a,k⟩ := hl hz
  refine ⟨j.here,j.same,?_⟩
  intro N Q V D' g H' hg hp
  obtain ⟨r,hr⟩ := changing system N
  obtain ⟨he,hi,_,K,hK,hm,_⟩ := k.calibrated H' hg hp hr
  rw [Endpoint.LimitCase.energy] at he
  rw [straight] at hi
  refine ⟨he,hi,fun hG => ?_⟩
  rw [hr.one_of_same (show system.G=N.G from hG.symm),same_scale] at hm
  exact fixed_example hK hm

end Impact

end Tidal.LongRange

end ThreeBody.Space
