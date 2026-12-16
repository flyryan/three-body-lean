module

public import ThreeBody.SpaceFlyoutCoulombImpactFingerprint

/-! # The two algebraic possibilities for the angular factor -/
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

namespace Fingerprint
variable (j : Fingerprint p τ M e h ι a) (k : Fingerprint p τ N e' h₀ ε b)
include j k


lemma marker_eq (hd : deriv p τ ≠ 0) : marker M=marker N := by
  rw [←Real.sq_sqrt (Inertia.marker_pos M).le,j.fit.exterior_eq k.fit hd,
    Real.sq_sqrt (Inertia.marker_pos N).le]

lemma all_coeff (hd : deriv p τ ≠ 0) :
    6*signature M*ambient (√(marker M)) (p τ)*(contrast M a-contrast N b) =
      4*(h^3-h₀^3)/75 := by
  have hc := (j.trace.unique k.trace).2.2.2.2
  rw [←j.marker_eq k hd,←(j.fit.magnitude k.fit).1,tidalCoeff,tidalCoeff] at hc
  linarith only [hc]

theorem contrast_eq (hd : deriv p τ ≠ 0) (hh : h₀=h) : contrast M a=contrast N b := by
  have hx := j.all_coeff k hd
  have hp := ambient_pos (Real.sqrt_pos.mpr (Inertia.marker_pos M)) j.fit.positive
  have ht := j.fit.sharp
  rw [hh,sub_self,mul_zero,zero_div] at hx
  exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (by positivity))

theorem info (hd : deriv p τ ≠ 0) :
    (h₀=h ∧ e'=e ∧ ε=ι ∧ contrast M a=contrast N b) ∨
    (h₀= -h ∧ e'=e-h/5 ∧ ε=ι+18*h*p τ/5 ∧
     6*signature M*ambient (√(marker M)) (p τ)*(contrast M a-contrast N b) =
       8*h^3/75) := by
  rcases j.fit.possibilities k.fit (j.fit.exterior_eq k.fit hd) with ⟨hh,he,hs⟩|⟨hh,he,hs⟩
  · exact Or.inl ⟨hh,he,hs,j.contrast_eq k hd hh⟩
  right
  refine ⟨hh,he,hs,?_⟩
  rw [j.all_coeff k hd,hh]
  ring

theorem correct (hd : deriv p τ ≠ 0) (hm : M.m₂=M.m₃) (ha : a=2 ∨ a= -1)
    (hh : h₀=h) (hr : compatible M.G N.G r) :
    e'=e ∧ ε=ι ∧ ScaleMatch M N r ∧ a=b := by
  have hs := (j.fit.magnitude k.fit).1
  have he := j.marker_eq k hd
  have hu := j.contrast_eq k hd hh
  have hn := ratio_forced hm hs he ha k.bounds hu
  have hj := j.fit.signs k.fit (j.fit.exterior_eq k.fit hd) (by rw [hh]; exact mul_self_nonneg h)
  exact ⟨hj.2.1,hj.2.2,recover_mass_ratio hr he hs hn.1,hn.2⟩

theorem aligned (hd : deriv p τ ≠ 0) (hc : a=b) (hv : a≠0)
    (hh : h₀=h) (hr : compatible M.G N.G r) : ScaleMatch M N r := by
  have hs := j.contrast_eq k hd hh
  rw [contrast,contrast,←hc,div_eq_mul_inv,div_eq_mul_inv,mul_right_inj' hv,inv_inj,add_right_inj] at hs
  exact recover_mass_ratio hr (j.marker_eq k hd) (j.fit.magnitude k.fit).1 hs

end Fingerprint

end Impact

end Tidal.LongRange

end ThreeBody.Space
