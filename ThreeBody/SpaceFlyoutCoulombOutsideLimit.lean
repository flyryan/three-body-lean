module

public import ThreeBody.SpaceFlyoutCoulombExteriorSize

/-! # The departing body's contribution to the apparent radial force -/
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
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}

namespace Echo
variable {z₁ z₂ p q p₀ q₀ p₁ p₂ v₁ v₂ : ℝ → ℝ}
  {k k₁ k₂ b₁ b₂ x₁ x₂ y₁ y₂ σ τ η ε δ h u l β α C₀ : ℝ}
  {w₀ : ℕ → ℝ}
open Detection (rho innerRadius outerRadius positive_gravity)
open BoundedPair (binding binding_pos)
variable {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {W' : E}

def remainder (M : Masses) (f : ℝ → Triple3) (t : ℝ) :=
  M.binding (f t) - binding M / lengthAt f t

namespace Apart
variable (j : Apart M e D f W)
include j

lemma loses_binding : Tendsto (remainder M f) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun t => ?_) ?_
    (j.far.const_div_atTop (outerMass M * Detection.gravity M))
  · have hab := div_nonneg (mul_nonneg (mul_nonneg M.grav.le M.h₁.le) M.h₂.le)
      (norm_nonneg ((f t).2.1 - (f t).1))
    have hac := div_nonneg (mul_nonneg (mul_nonneg M.grav.le M.h₁.le) M.h₃.le)
      (norm_nonneg ((f t).2.2 - (f t).1))
    unfold remainder Masses.binding binding lengthAt Detection.innerRadius pair
    linarith only [hab,hac]
  filter_upwards [j.live] with t ht
  exact sub_le_iff_le_add'.mpr (BoundedPair.binding_le M ht.2 le_rfl)

lemma radial_effect :
    Tendsto (fun t => ⟪jacobi M f t,force M f t⟫) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (j.far.const_div_atTop (2*Detection.gravity M))
  obtain ⟨b,_,hb⟩ := j.small
  filter_upwards [j.live,hb,j.far.eventually (eventually_ge_atTop b)] with t ht hl hh
  have hy : ‖jacobi M f t‖ ≤ 2*separation (f t) := by
    change outerRadius M (f t) ≤ _
    change innerRadius (f t) ≤ _ at hl
    have hh' : b ≤ separation (f t) := hh
    linarith only [(abs_le.mp (Ejection.near_pair M (f t))).1,hl,hh']
  rw [Real.norm_eq_abs]
  calc
    _ ≤ ‖jacobi M f t‖ * ‖force M f t‖ := abs_real_inner_le_norm _ _
    _ ≤ 2 * separation (f t) * (Detection.gravity M / separation (f t)^2) :=
      mul_le_mul hy (BoundedPair.pull_bound ht.2 le_rfl) (norm_nonneg _)
        (mul_nonneg zero_le_two ht.2.le)
    _ = _ := by have hs := ht.2.ne'; field_simp

lemma curvature : Tendsto (outerDD M f) atTop (𝓝 (2*leading M W)) := by
  unfold outerDD leading
  simpa only [add_zero,mul_assoc] using
    ((j.speed.norm.pow 2).add j.radial_effect).const_mul (2*outerMass M)

end Apart

end Echo

end Tidal.LongRange

end ThreeBody.Space
