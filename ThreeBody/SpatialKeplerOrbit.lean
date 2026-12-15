module

public import ThreeBody.SpatialKeplerInverse

/-! # An exact collision-free elliptic Kepler motion -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Scattering
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R : ℝ} {n i : ℕ}

namespace Ellipse
variable (l : Ellipse)

/-- Relative position in units of the semimajor axis. -/
def shape (u : ℝ) := l.factor u • l.F u + l.rise u • l.H u
def tangent (u : ℝ) := (l.factor u)⁻¹ • l.H u

lemma shape_size (u : ℝ) : ‖l.shape u‖ = l.factor u :=
  (sq_eq_sq₀ (norm_nonneg _) (l.positive _).le).mp (l.basis u).transverse

lemma factor_rate (u : ℝ) : HasDerivAt l.factor (l.rise u) u := by
  convert! (side_rate l.p l.q u).const_sub 1 using 1
  rw [neg_neg]
  rfl

lemma shape_rate (u : ℝ) : HasDerivAt l.shape (l.H u) u := by
  convert! ((l.factor_rate u).smul (turn_rate l.first l.second u)).add
    ((turn_rate l.p l.q u).smul (side_rate l.first l.second u)) using 1
  unfold H factor rise fall
  module

lemma tangent_rate (u : ℝ) :
    HasDerivAt l.tangent (-((l.factor u)^2)⁻¹ • l.shape u) u := by
  convert! ((l.factor_rate u).inv (l.positive u).ne').smul (side_rate l.first l.second u)
    using 1
  rw [shape,smul_add,smul_smul,smul_smul,F,H]
  have hd := l.positive u
  rw [show -((l.factor u)^2)⁻¹ * l.factor u = -(l.factor u)⁻¹ by field_simp]
  module

/-- κ is the pair's gravitational parameter. K is the square root of
twice the magnitude of the limiting specific energy. -/
def position (κ K t : ℝ) := (κ/K^2) • l.shape (l.angle (K^3/κ) t)
def velocity (κ K t : ℝ) := K • l.tangent (l.angle (K^3/κ) t)

lemma radius (hk : 0 < k) (ha : 0 < a) (t : ℝ) :
    ‖l.position k a t‖ = k/a^2 * l.factor (l.angle (a^3/k) t) := by
  rw [position,norm_smul,Real.norm_of_nonneg (by positivity),l.shape_size]

lemma clear (hk : 0 < k) (ha : 0 < a) (t : ℝ) :
    0 < ‖l.position k a t‖ := by
  rw [l.radius hk ha]
  exact mul_pos (by positivity) (l.positive _)

lemma move (hk : 0 < k) (ha : 0 < a) (t : ℝ) :
    HasDerivAt (l.position k a) (l.velocity k a t) t := by
  convert! ((l.shape_rate _).scomp t (l.angle_rate (a^3/k) t)).const_smul (k/a^2)
    using 1
  rw [velocity,tangent,smul_smul,smul_smul]
  congr 1
  field_simp

end Ellipse

end Tidal.Scattering

end ThreeBody.Space
