module

public import ThreeBody.SpaceFlyoutCoulombImpactTiltHigher

/-! # Exact parameters for cancellation of degrees sixteen and eighteen -/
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
namespace Tilted
/-- Collision data in physical units of length and time. The first
inner scale is one. The second is the positive square root of 5/6. -/
def k₀ := √(5/6 : ℝ)
def z₀ := √(3:ℝ)/3
def h₀ := (1-k₀^3)/9
def g₀ := 2/9+h₀
def Λ := (955-3888*h₀)/1456
def V₀ := (8575+872640*h₀)/257544
def a₂ := 4486868204/2165485051-67112581536*h₀/10827425255

/-- The common internal energy and the common centered total energy. -/
def inside := 5*Λ*a₂/9
def energy := inside+V₀/2-g₀

def one := slender Λ z₀ V₀ a₂ g₀ h₀
def two := wide Λ z₀ V₀ a₂ g₀ h₀

lemma angle : 3*z₀^2=1 := by
  rw [z₀,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  norm_num

lemma squared : k₀^2=5/6 := Real.sq_sqrt (by norm_num : (0:ℝ)≤5/6)

lemma equation : 17496*h₀^2-3888*h₀+91=0 := by
  have hh : k₀^6=(5/6:ℝ)^3 := by rw [show 6=2*3 by decide,pow_mul,squared]
  unfold h₀
  linear_combination 216*hh

lemma weight : Λ*16*h₀=g₀ := by
  unfold Λ g₀
  linear_combination (-2/819)*equation

lemma cancel16 : 257544*V₀-872640*h₀-8575=0 := by
  unfold V₀
  ring

lemma cancel18 : (915516*V₀-2669760*h₀-77175)*a₂-589680*h₀+82810=0 := by
  unfold V₀ a₂
  linear_combination (-331647155840/2165485051)*equation

lemma k_bounds : 91287/100000<k₀ ∧ k₀<91288/100000 := by
  have hp : 0≤k₀ := Real.sqrt_nonneg _
  constructor <;> nlinarith only [hp,squared]

lemma z_bounds : 577/1000<z₀ ∧ z₀<578/1000 := by
  have hp : 0≤z₀ := by unfold z₀; positivity
  constructor <;> nlinarith only [hp,angle]

lemma h_bounds : 2658/100000<h₀ ∧ h₀<2659/100000 := by
  unfold h₀
  rw [show k₀^3=(5/6)*k₀ by rw [pow_succ,squared]]
  constructor <;> linarith only [k_bounds.1,k_bounds.2]

lemma g_bounds : 24/100<g₀ ∧ g₀<25/100 := by
  unfold g₀
  constructor <;> linarith only [h_bounds.1,h_bounds.2]

lemma speed_pos : 0<V₀ := by
  unfold V₀
  linarith only [h_bounds.1]

lemma energy_pos : 0<energy := by
  have hi : 1/2<Λ := by unfold Λ; linarith only [h_bounds.2]
  have ha : 1<a₂ := by unfold a₂; linarith only [h_bounds.2]
  have hk : 1/2<Λ*a₂ := by nlinarith only [hi,ha]
  unfold energy inside
  linarith only [hk,speed_pos,g_bounds.2]

end Tilted

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
