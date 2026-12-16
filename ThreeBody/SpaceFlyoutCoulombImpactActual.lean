module

public import ThreeBody.SpaceFlyoutCoulombImpactSixteen
public import ThreeBody.SpatialRayRead

/-! # Physical realization of the ninth reading -/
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
/-- A prescribed first contact after an ordinary start. -/
structure Actual (M : Masses) (e t : ℝ) (x y d : E) (Q V : Triple3)
    (D : Set ℝ) (f : ℝ → Triple3) : Prop where
  maximal : MaximalFlight M Q V D f
  total : M.energyOf Q V=e
  sight : Sight M e D f t d
  place : jacobi M f t=x
  rate : deriv (jacobi M f) t=y
  positive : 0<t
  before : ∀ u∈Ico 0 t, u∈D ∧ Sundman.ordinary (f u)

theorem actual (M : Masses) (e : ℝ) (hx : 0<‖x‖) (y : E) (hd : ‖d‖=1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ Q V D f, Actual M e t x y d Q V D f := by
  filter_upwards [realize M e hx y hd,self_mem_nhdsWithin] with t ht hp
  obtain ⟨Q,V,D,f,H,h,j,hh,hv,hd⟩ := ht
  exact ⟨Q,V,D,f,H,h,j,hh,hv,hp,hd⟩

def ninth (M : Masses) (x y d : E) :=
  45/7*signature M*tideRate M x y d

namespace Actual
variable (j : Actual M e t x y d Q V D f)
include j

lemma ordinary : Sundman.ordinary Q := by
  rw [←j.maximal.position]
  exact (j.before 0 ⟨le_rfl,j.positive⟩).2

lemma regular : RecordAt (inertiaAt M f) t :=
  recordAt j.maximal j.ordinary j.sight.here

lemma measures : Inclination (seven M e x y d) (eighth M e x y d) (ninth M x y d)
    (inertiaAt M f) t := by
  have k := reading j.sight j.place j.rate
  obtain ⟨A,b,v,hp⟩ := j.sight.inclination
  obtain ⟨he,hf⟩ := extra_unique k hp.eight
  have hv := (j.sight.seven_limits.unique hp.2.2).2.2.2.2.2.2
  rw [j.place,j.rate] at hv
  rw [he,hf,ninth,hv]
  exact hp

lemma compatible (k : Actual M e' t x' y' d' Q' V' D' f')
    (hs : seven M e x y d=seven M e' x' y' d')
    (ht : eighth M e x y d=eighth M e' x' y' d') :
    Eight (inertiaAt M f) t (inertiaAt M f') t ∧
    Lead 9 (fun u => sample (inertiaAt M f) t u-sample (inertiaAt M f') t u)
      (15/7*(signature M)^((3:ℝ)⁻¹)*(tideRate M x y d-tideRate M x' y' d')) := by
  have h₁ := j.measures
  have h₂ := k.measures
  rw [←hs,←ht] at h₂
  refine ⟨⟨_,_,h₁.eight,h₂.eight⟩,?_⟩
  have hp := sig_pos M
  have he : (signature M ^ ((3:ℝ)⁻¹))^3=signature M := by
    simpa using Real.rpow_inv_natCast_pow hp.le (by decide : (3:ℕ)≠0)
  have ha := Compare.same h₁ h₂ (show (signature M ^ ((3:ℝ)⁻¹))^3=
    (seven M e x y d).residue from he) (by positivity)
  rw [he,ninth,ninth] at ha
  convert! ha using 1
  field_simp
  ring

end Actual
end Fork

end Impact

end Tidal.LongRange

end ThreeBody.Space
