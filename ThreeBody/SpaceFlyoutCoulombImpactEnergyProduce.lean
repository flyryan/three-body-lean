module

public import ThreeBody.SpaceFlyoutCoulombImpactEnergyDirections

/-! # Whole-line launches with prescribed impact energy data -/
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
namespace PairEnergy
open Fork (Actual)
open Shooting.Inclined (total vector_eq angular_vector)

/-- The free variables are the signed inner coefficient a and the
squared transverse speed v. The spectator distance is one. -/
def budget (M : Masses) (ℓ a v : ℝ) :=
  innerMass M*ℓ^2*(5*a/9)+outerMass M*(v/2-M.G*M.total)

abbrev Stage (M : Masses) (ℓ τ a v z : ℝ) (Q V : Triple3) (f : ℝ → Triple3) :=
  Actual M (budget M ℓ a v) τ pole (speed v) (ray z) Q V univ f

theorem produce (M : Masses) (ℓ a : ℝ) (hv : 0<v) (hr : b^2≤1) :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), ∃ Q V f, Stage M ℓ τ a v b Q V f := by
  have hx : 0<‖pole‖ := by rw [pole_length];exact zero_lt_one
  filter_upwards [Fork.actual M (budget M ℓ a v) hx (speed v) (ray_unit hr)] with τ hτ
  obtain ⟨Q,V,D,f,j⟩ := hτ
  have h : D=univ := by
    have hk := j.sight.spin j.maximal.flight.origin
      (show Sundman.ordinary (f 0) by rw [j.maximal.position];exact j.ordinary)
    rw [j.maximal.position,j.maximal.velocity.deriv,Drifting.outerSpin,j.place,j.rate] at hk
    by_contra he
    apply nonzero (M:=M) hv
    rw [←hk]
    apply vector_eq
    intro x y
    rw [←angular_vector,inner_zero_left]
    by_contra h'
    exact he (j.maximal.all x y h')
  subst D
  exact ⟨Q,V,f,j⟩

abbrev DataAt (M : Masses) (ℓ τ a v z : ℝ) (f : ℝ → Triple3) :=
  Readout (term (chart (inertiaAt M f) τ)) (outerMass M) (innerMass M*ℓ^2)
    z 0 0 v a (M.G*M.total) (M.G*M.m₁) 0 (left M*right M*ℓ^2)

theorem at_stage (same : M.m₂=M.m₃) (j : Stage M ℓ τ a v b Q V f)
    (hv : 0<v) (hl : ℓ^3=9*gm M/2) :
    DataAt M ℓ τ a v b f := by
  have hh := Site.inner_energy M (budget M ℓ a v) f τ
  rw [j.sight.exterior_at,j.place,j.rate,pole_length,speed_sq hv,
    Detection.gravity,div_one,budget] at hh
  have hL := lead_pos hl
  have hi : 9*instant M (budget M ℓ a v) f τ/(5*ℓ^2)=a := by
    apply (div_eq_iff (by positivity : 5*ℓ^2≠0)).mpr
    apply mul_left_cancel₀ (inner_pos M).ne'
    unfold budget
    linarith only [hh]
  have k := physical j.sight hl j.maximal j.ordinary
  have hm : left M-right M=0 := by simp [left,right,same]
  unfold Physical at k
  rw [j.place,j.rate,pole_length,side,normal,dot,speed_sq hv,hi,hm] at k
  simpa only [one_pow,mul_one,div_one,zero_mul] using k

end PairEnergy

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
