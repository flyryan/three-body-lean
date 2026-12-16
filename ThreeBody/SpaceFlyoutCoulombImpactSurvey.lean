module

public import ThreeBody.SpaceFlyoutCoulombImpactMatrix

/-! # Three distinct singular strengths suffice without prior knowledge of the total mass -/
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
/-- Measured strengths from the scalar curve, in the order of the given dates. -/
structure Survey (p : ℝ → ℝ) (s t u η β α : ℝ) : Prop where
  A : Pulse p s η
  B : Pulse p t β
  C : Pulse p u α
  ab : η ≠ β
  ac : η ≠ α
  bc : β ≠ α

lemma Survey.transport (j : Survey p s t u η β α)
    (h₁ : p =ᶠ[𝓝 s] q) (h₂ : p =ᶠ[𝓝 t] q) (h₃ : p =ᶠ[𝓝 u] q) :
    Survey q s t u η β α :=
  ⟨j.A.transport h₁,j.B.transport h₂,j.C.transport h₃,j.ab,j.ac,j.bc⟩

lemma decode (j : Pulse (inertiaAt M f) τ η)
    (H : MaximalFlight M Q V D f) (ht : τ ∈ D)
    (ha : Excluded M f τ a) (k : Ordered M a b c) : η=code M.G b c := by
  have hj := at_slot H ht ha k.encode
  exact tendsto_nhds_unique j.2 hj.pulse.2

def Visit (M : Masses) (f : ℝ → Triple3) (s t u a b c : ℝ) :=
  Ordered M a b c ∧ Excluded M f s a ∧ Excluded M f t b ∧ Excluded M f u c

theorem Survey.solve (j : Survey (inertiaAt M f) s t u η β α)
    (H : MaximalFlight M Q V D f) (hs : s ∈ D) (ht : t ∈ D) (hu : u ∈ D) :
    ∃ a b c, Calibrated M.G η β α a b c ∧ Visit M f s t u a b c := by
  obtain ⟨N,hN,rfl,h₁⟩ := j.A.point H hs
  obtain ⟨N₁,hN₁,rfl,h₂⟩ := j.B.point H ht
  obtain ⟨N₂,hN₂,rfl,h₃⟩ := j.C.point H hu
  have k := ordered_of hN hN₁ hN₂ j.ab j.ac j.bc
  exact ⟨_,_,_,⟨N.h₁,N₁.h₁,N₂.h₁,decode j.A H hs h₁ k,
    decode j.B H ht h₂ k.rot,decode j.C H hu h₃ k.rot.rot⟩,k,h₁,h₂,h₃⟩

theorem Survey.exact (j : Survey (inertiaAt M f) s t u η β α)
    (H : MaximalFlight M Q V D f) (hs : s ∈ D) (ht : t ∈ D) (hu : u ∈ D)
    (hc : Calibrated M.G η β α a b c) :
    Visit M f s t u a b c := by
  obtain ⟨x,y,z,k,hk⟩ := j.solve H hs ht hu
  obtain ⟨rfl,rfl,rfl⟩ := hc.unique M.grav k
  exact hk

theorem Survey.two_systems (j : Survey (inertiaAt M f) s t u η β α)
    (H : MaximalFlight M Q V D f) (H' : MaximalFlight N Q' V' D' f') (hg : N.G=M.G)
    (hs : s ∈ D) (ht : t ∈ D) (hu : u ∈ D) (hs' : s ∈ D') (ht' : t ∈ D') (hu' : u ∈ D')
    (h₁ : inertiaAt M f =ᶠ[𝓝 s] inertiaAt N f') (h₂ : inertiaAt M f =ᶠ[𝓝 t] inertiaAt N f')
    (h₃ : inertiaAt M f =ᶠ[𝓝 u] inertiaAt N f') :
    ∃ a b c, Calibrated M.G η β α a b c ∧ Visit M f s t u a b c ∧
      Visit N f' s t u a b c := by
  obtain ⟨a,b,c,hk,hv⟩ := j.solve H hs ht hu
  exact ⟨a,b,c,hk,hv,(j.transport h₁ h₂ h₃).exact H' hs' ht' hu' (hg.symm ▸ hk)⟩

end Impact

end Tidal.LongRange

end ThreeBody.Space
