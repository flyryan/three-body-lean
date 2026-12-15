module

public import ThreeBody.SpaceFlyoutCoulombInversion

/-! # Smooth exterior size and its curvature for any escaping bounded pair -/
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

/-- Either positive or zero limiting outer speed, and possible inner collisions. -/
structure Apart (M : Masses) (e : ℝ) (D : Set ℝ) (f : ℝ → Triple3) (W : E) : Prop where
  flow : Flight M e D f
  full : Ici 0 ⊆ D
  small : ∃ b > 0, ∀ᶠ t in atTop, lengthAt f t ≤ b
  far : Tendsto (fun t => separation (f t)) atTop atTop
  speed : Tendsto (deriv (jacobi M f)) atTop (𝓝 W)

def inside (M : Masses) (f : ℝ → Triple3) (t : ℝ) := innerMass M * lengthAt f t ^ 2
def outerSize (M : Masses) (f : ℝ → Triple3) (t : ℝ) := outerMass M * rho M f t ^ 2
def outerD (M : Masses) (f : ℝ → Triple3) (t : ℝ) :=
  2*outerMass M * ⟪jacobi M f t,deriv (jacobi M f) t⟫
def outerDD (M : Masses) (f : ℝ → Triple3) (t : ℝ) :=
  2*outerMass M * (‖deriv (jacobi M f) t‖^2+⟪jacobi M f t,force M f t⟫)
def leading (M : Masses) (W : E) := outerMass M * ‖W‖^2
def coefficient (M : Masses) := 2 * binding M * √(innerMass M)
def cost (M : Masses) (e : ℝ) (W : E) := 4*e - 2*leading M W

lemma size_eq (M : Masses) (f : ℝ → Triple3) (t : ℝ) :
    inertiaAt M f t = inside M f t + outerSize M f t := Forward.split_size M f t

lemma inside_nonneg (M : Masses) (f : ℝ → Triple3) (t : ℝ) :
    0 ≤ inside M f t := mul_nonneg (inner_pos M).le (sq_nonneg _)

lemma coefficient_pos (M : Masses) : 0 < coefficient M :=
  mul_pos (mul_pos two_pos (binding_pos M)) (Real.sqrt_pos.mpr (inner_pos M))

lemma inside_root (M : Masses) (f : ℝ → Triple3) (t : ℝ) :
    √(inside M f t) = √(innerMass M)*lengthAt f t := by
  rw [inside,Real.sqrt_mul (inner_pos M).le,Real.sqrt_sq (show 0 ≤ lengthAt f t from norm_nonneg _)]

lemma exterior_first (H : Flight M e D f) (ht : t ∈ D) (hh : 0 < separation (f t)) :
    HasDerivAt (outerSize M f) (outerD M f t) t := by
  have hd := (Ejection.spectator_diff (H.laws _ ht) hh).hasDerivAt
  have eq : outerSize M f = fun t => outerMass M * ⟪jacobi M f t,jacobi M f t⟫ := by
    funext u
    rw [real_inner_self_eq_norm_sq]; rfl
  rw [eq]
  convert! (hd.inner ℝ hd).const_mul (outerMass M) using 1
  rw [outerD,real_inner_comm (deriv _ t)]
  ring

lemma exterior_second (H : Flight M e D f) (ht : t ∈ D) (hh : 0 < separation (f t)) :
    HasDerivAt (outerD M f) (outerDD M f t) t := by
  have hd := (Ejection.spectator_diff (H.laws _ ht) hh).hasDerivAt
  have ha := Ejection.spectator_law H ht hh
  convert! (hd.inner ℝ ha).const_mul (2*outerMass M) using 1
  rw [real_inner_self_eq_norm_sq,add_comm,outerDD]

namespace Apart
variable (j : Apart M e D f W)
include j

lemma live : ∀ᶠ t in atTop, t ∈ D ∧ 0 < separation (f t) := by
  filter_upwards [eventually_ge_atTop (0:ℝ),j.far.eventually
    (eventually_gt_atTop (0:ℝ))] with t ht hh
  exact ⟨j.full ht,hh⟩

lemma bounded : Finite (inside M f) := by
  obtain ⟨b,_,hb⟩ := j.small
  refine ⟨innerMass M*b^2,mul_nonneg (inner_pos M).le (sq_nonneg _),?_⟩
  filter_upwards [hb] with t ht
  rw [abs_of_nonneg (inside_nonneg _ _ _)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht 2) (inner_pos M).le

lemma outer_rates :
    ∀ᶠ t in atTop, HasDerivAt (outerSize M f) (outerD M f t) t ∧
      HasDerivAt (outerD M f) (outerDD M f t) t :=
  j.live.mono fun _ ht => ⟨exterior_first j.flow ht.1 ht.2,exterior_second j.flow ht.1 ht.2⟩

end Apart

end Echo

end Tidal.LongRange

end ThreeBody.Space
