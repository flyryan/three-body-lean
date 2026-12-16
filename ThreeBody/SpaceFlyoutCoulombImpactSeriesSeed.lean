module

public import ThreeBody.SpaceFlyoutCoulombImpactSeriesSystem

/-! # The free contact data are fixed by physical positions and energy -/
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
/-- Five free scalars left by the regular singular equations, including
the angle cosine and inner energy at a simultaneous vanishing gap. -/
structure Initial where
  z : ℝ
  a₂ : ℝ
  f₃ : ℝ
  g₃ : ℝ
  j₆ : ℝ

structure Seeded (b : Initial) (v₀ : Rows) : Prop where
  a₀ : v₀.a 0=1
  b₀ : v₀.b 0=b.z
  c₀ : v₀.c 0=1
  d₀ : v₀.d 0=0
  e₀ : v₀.e 0=0
  f₀ : v₀.f 0=0
  g₀ : v₀.g 0=0
  h₀ : v₀.h 0=0
  i₀ : v₀.i 0=0
  j₀ : v₀.j 0=0
  a₂ : v₀.a 2=b.a₂
  i₂ : v₀.i 2=0
  f₃ : v₀.f 3=b.f₃
  g₃ : v₀.g 3=b.g₃
  j₆ : v₀.j 6=b.j₆

def initial (ℓ R H : ℝ) (x y d : E) : Initial where
  z := ⟪x,d⟫/R
  a₂ := 9*H/(5*ℓ^2)
  f₃ := 3*⟪y,d⟫/R
  g₃ := 3*⟪x,y⟫/R^2
  j₆ := 9*‖y‖^2/R^2

def signal (i a : ℝ) (v₀ : Rows) (n : ℕ) :=
  i*v₀.c n+a*offset 4 v₀.a n

namespace Frame
variable {R : ℝ} (l : Frame M e D f τ d ℓ R X Y)
include l

lemma mixed_two : term (fun u => ⟪euler X u,euler Y u⟫) 2=0 := by
  have hx := euler_analytic l.ax
  have hy := euler_analytic l.ay
  apply term_lead (expand_dot hx hy).reg
  have h₃ : Lead 3 (fun u => ⟪euler X u,euler Y u⟫)
      ((3/R)*⟪euler X 0,deriv (jacobi M f) τ⟫) := by
    have hv := (hx.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).inner
      (𝕜:=ℝ) l.limit_speed
    simpa only [Lead,real_inner_smul_right,div_eq_inv_mul] using hv
  exact h₃.lower (by decide)

lemma seeded :
    Seeded (initial ℓ R (instant M e f τ) (jacobi M f τ) (deriv (jacobi M f) τ) d)
      (rows (constants M ℓ R) X Y) := by
  constructor
  · simp only [rows,term_zero,real_inner_self_eq_norm_sq,l.x₀,l.unit,one_pow]
  · simp only [rows,term_zero,l.y₀,l.x₀,real_inner_smul_right,real_inner_comm d,
      initial,div_eq_inv_mul]
  · simp only [rows,term_zero,real_inner_self_eq_norm_sq,l.outer_unit,one_pow]
  · simp [rows,term_zero,euler]
  · simp [rows,term_zero,euler]
  · simp [rows,term_zero,euler]
  · simp [rows,term_zero,euler]
  · simp [rows,term_zero,euler]
  · simp [rows,term_zero,euler]
  · simp [rows,term_zero,euler]
  · exact l.inner_second
  · exact l.mixed_two
  · simp only [rows,initial,l.third l.ax,l.x₀,real_inner_comm d]
    ring
  · simp only [rows,initial,l.third l.ay,l.y₀,real_inner_smul_left]
    ring
  simp only [rows,initial,l.sixth]
  ring

theorem expansion :
    term (chart (inertiaAt M f) τ) =
      signal (outerMass M*R^2) (innerMass M*ℓ^2) (rows (constants M ℓ R) X Y) := by
  rw [funext l.normalized_sensor]
  exact (((expand_dot l.ay l.ay).scale _).add (((expand_dot l.ax l.ax).shift 4).scale _)).coeff

end Frame

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
