module

public import ThreeBody.SpaceFlyoutCoulombImpactDisplaced

/-! # Even and odd contributions to the two Jacobi accelerations -/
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
def excess (M : Masses) (f : ℝ → Triple3) (t : ℝ) :=
  (M.G*M.m₁) • ((Flyout.right M)^2 • bent M f (-Flyout.right M) t -
    (Flyout.left M)^2 • bent M f (Flyout.left M) t)

def offsetError (M : Masses) (f : ℝ → Triple3) (t : ℝ) :=
  (M.G*M.total) • (Flyout.left M • (Flyout.right M)^2 • bent M f (-Flyout.right M) t +
    Flyout.right M • (Flyout.left M)^2 • bent M f (Flyout.left M) t)

lemma Site.inner_pull (j : Site M e D f τ) :
    ∀ᶠ t in 𝓝[≠] τ, Bounds.field M (f t) =
      lengthAt f t • (M.G*M.m₁) • stretch (-jacobi M f t) (rayAt f t)
      +lengthAt f t^2 • excess M f t := by
  filter_upwards [j.pulled] with t ht
  rw [Bounds.field,ht.1,ht.2]
  unfold correction excess
  rw [show Flyout.left M = 1-Flyout.right M by linarith only [Flyout.split M]]
  module

lemma Site.outer_pull (j : Site M e D f τ) :
    ∀ᶠ t in 𝓝[≠] τ, Ejection.force M f t =
      Detection.gravity M • pull (-jacobi M f t)+lengthAt f t^2 • offsetError M f t := by
  filter_upwards [j.pulled] with t ht
  rw [Ejection.force,Flyout.offset_accel,ht.1,ht.2]
  unfold correction offsetError Detection.gravity
  rw [show Flyout.left M = 1-Flyout.right M by linarith only [Flyout.split M]]
  module

def octupole (M : Masses) (x d : E) :=
  (M.G*M.m₁)*(Flyout.left M-Flyout.right M)*oddPart x d

theorem Sight.skew (j : Sight M e D f τ d) :
    Tendsto (fun t => ⟪rayAt f t,excess M f t⟫) (𝓝[≠] τ)
      (𝓝 (3*octupole M (jacobi M f τ) d)) := by
  have h := (((j.bent_limit (-Flyout.right M)).const_smul ((Flyout.right M)^2)).sub
    ((j.bent_limit (Flyout.left M)).const_smul ((Flyout.left M)^2))).const_smul (M.G*M.m₁)
  convert! j.ray.inner (𝕜 := ℝ) h using 2
  rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    bend_inner (by rw [norm_neg]; exact j.radius_pos) j.unit,oddPart_neg,octupole,
    show Flyout.left M = 1-Flyout.right M by linarith only [Flyout.split M]]
  ring

lemma Sight.bound (j : Sight M e D f τ d) :
    ∃ w, Tendsto (offsetError M f) (𝓝[≠] τ) (𝓝 w) :=
  ⟨_,((((j.bent_limit (-Flyout.right M)).const_smul ((Flyout.right M)^2)).const_smul
    (Flyout.left M)).add (((j.bent_limit (Flyout.left M)).const_smul ((Flyout.left M)^2)).const_smul
      (Flyout.right M))).const_smul (M.G*M.total)⟩

end Impact

end Tidal.LongRange

end ThreeBody.Space
