module

public import ThreeBody.SpaceFlyoutCoulombImpactCalibrationTwo

/-! # Two different binary collision signals with one nonzero inertia derivative -/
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
/-- All measurements in this definition are from p at the two dates.
Only one date needs first-order drift. -/
structure Mixed (p : ℝ → ℝ) (s t η β ω : ℝ) : Prop where
  data : ∃ e h ι, Fit p s η e h ω ι
  second : Pulse p t β
  moving : deriv p s ≠ 0
  different : η ≠ β

lemma Mixed.transport (j : Mixed p s t η β ω)
    (hs : p =ᶠ[𝓝 s] q) (ht : p =ᶠ[𝓝 t] q) : Mixed q s t η β ω := by
  obtain ⟨_,_,_,k⟩ := j.data
  exact ⟨⟨_,_,_,k.transport hs⟩,j.second.transport ht,hs.deriv.eq_of_nhds ▸ j.moving,j.different⟩

lemma Mixed.unique (j : Mixed p s t η β ω) (k : Mixed p s t δ γ ε) :
    η=δ ∧ β=γ ∧ ω=ε := by
  obtain ⟨_,_,_,hj⟩ := j.data
  obtain ⟨_,_,_,hk⟩ := k.data
  exact ⟨(hj.magnitude hk).1,tendsto_nhds_unique j.second.2 k.second.2,hj.exterior_eq hk j.moving⟩

def VisitsTwo (M : Masses) (f : ℝ → Triple3) (s t a b c : ℝ) :=
  Ordered M a b c ∧ Excluded M f s a ∧ Excluded M f t b

theorem Mixed.solve (j : Mixed (inertiaAt M f) s t η β ω)
    (H : MaximalFlight M Q V D f) (hs : s ∈ D) (ht : t ∈ D) :
    ∃ a b c, TwoMass M.G η β ω a b c ∧ VisitsTwo M f s t a b c := by
  obtain ⟨_,_,_,k⟩ := j.data
  obtain ⟨_,_,a,h₁,ha,hk⟩ := k.sample.pulse.fit H hs
  obtain rfl := k.exterior_eq hk j.moving
  obtain ⟨_,_,b,h₂,hb,_⟩ := j.second.fit H ht
  obtain ⟨c,hc⟩ := slots_order h₁ h₂ j.different
  exact ⟨a,b,c,calibrate hc h₁ h₂,hc,ha,hb⟩

theorem Mixed.exact (j : Mixed (inertiaAt M f) s t η β ω)
    (H : MaximalFlight M Q V D f) (hs : s ∈ D) (ht : t ∈ D)
    (hk : TwoMass M.G η β ω a b c) : VisitsTwo M f s t a b c := by
  obtain ⟨x,y,z,hv,hh⟩ := j.solve H hs ht
  obtain ⟨rfl,rfl,rfl⟩ := hk.unique M.grav hv
  exact hh

theorem mixed_iff (H : MaximalFlight M Q V D f) (hs : s ∈ D) (ht : t ∈ D) :
    (∃ η β ω, Mixed (inertiaAt M f) s t η β ω) ↔
      deriv (inertiaAt M f) s ≠ 0 ∧ ∃ a b, Excluded M f s a ∧ Excluded M f t b ∧ a≠b := by
  constructor
  · rintro ⟨η,β,ω,j⟩
    obtain ⟨_,_,_,k⟩ := j.data
    obtain ⟨a,b,_,_,_,ha,hb⟩ := j.solve H hs ht
    exact ⟨j.moving,a,b,ha,hb,(k.sample.pulse.distinct H hs ht j.second ha hb).mp j.different⟩
  rintro ⟨hd,a,b,ha,hb,hab⟩
  obtain ⟨η,_,ω,_,k⟩ := actual_fit H hs ha
  obtain ⟨β,hk⟩ := pulse_of H ht hb
  exact ⟨η,β,ω,⟨_,_,_,k⟩,hk,hd,(k.sample.pulse.distinct H hs ht hk ha hb).mpr hab⟩

end Impact

end Tidal.LongRange

end ThreeBody.Space
