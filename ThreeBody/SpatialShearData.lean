module

public import ThreeBody.SpatialShearLine

/-! # Input bounds for arbitrary masses and an arbitrary initial time -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shear
open Burrau
open Flyout (innerMass outerMass inner_pos outer_pos)
open Shooting.Inclined (total angular_vector)
open BoundedPair (Tail Trial Outcome turn lengthAt clearance)
open Ejection (jacobi separation radialSpeed)
open Detection (innerRadius rho)
open RadialPhase (Leg lenz reaction response)
open LongRange (Contacts RepeatTest moment_scale moment_add moment_self)
open Average (area_right)
open Beyond (combined ratio outer)
variable {M : Masses} {Q V P Z : Triple3} {X Y : ℝ → E}
  {x y z u w K N : E} {D : Set ℝ} {f : ℝ → Triple3}
  {p q t s r T e v L a b c d j k S A B R σ : ℝ}

/-- The angular and shape errors have the same units only after choosing
a unit system. These numerical bounds refer to that fixed system. -/
def size (M : Masses) (σ : ℝ) (f : ℝ → Triple3) (t : ℝ) :=
  max ‖combined M f t‖ (max ‖BoundedPair.turn f t‖ ‖errorVec M σ f t‖)

lemma size_le : size M σ f t ≤ S ↔
    ‖combined M f t‖ ≤ S ∧ ‖BoundedPair.turn f t‖ ≤ S ∧ ‖errorVec M σ f t‖ ≤ S := by
  simp only [size,max_le_iff]

lemma nonneg (M : Masses) (σ : ℝ) (f : ℝ → Triple3) (t : ℝ) :
    0 ≤ size M σ f t := (norm_nonneg _).trans (le_max_left _ _)

def torqueCost (M : Masses) (L a : ℝ) := 6*(M.G*M.m₁)*(L+a/gm M)
def lenzCost (M : Masses) (L a : ℝ) := (2*(M.G*M.m₁)*L+torqueCost M L a*a)/gm M
def poleCost (M : Masses) (L a d : ℝ) := 1+ratio M+lenzCost M L a/d

/-- A certified outgoing ray. The length and speed bounds are chosen
at its start, before any later inner passages. -/
structure Data (g : Leg M f) (σ d q a : ℝ) : Prop where
  start : Sundman.ordinary (f g.T)
  sign : |σ| ≤ 1
  wide : g.L ≤ d
  clear : d ≤ clearance M g.L f g.T
  speed : ∀ t ≥ g.T, lengthAt f t * ‖pair (deriv f t)‖^2 ≤ q
  radius : g.L*q ≤ a^2
  positive : 0 ≤ a

variable {g : Leg M f}
namespace Data
variable (h : Data g σ d q a)
include h

lemma pos : 0 < d := g.tail.pos.trans_le h.wide

lemma cost : 0 < torqueCost M g.L a := by
  have h₁ := mul_pos M.grav M.h₁
  have h₂ := gm_pos M
  have h₃ := h.positive
  have hl := g.tail.pos
  unfold torqueCost
  positivity

lemma drift : 0 < lenzCost M g.L a := by
  have h₁ := mul_pos M.grav M.h₁
  have h₂ := gm_pos M
  have h₃ := h.positive
  have hl := g.tail.pos
  have ht := h.cost
  unfold lenzCost
  positivity

lemma cost_pos : 0 < poleCost M g.L a d := by
  have h₁ := h.pos
  have h₂ := Beyond.ratio_pos M
  have ht := h.drift
  unfold poleCost
  positivity

lemma lower (ht : g.T ≤ t) : d ≤ clearance M g.L f t := by
  apply h.clear.trans
  unfold clearance
  linarith only [g.tail.grows t ht,mul_nonneg g.tail.pace.le (sub_nonneg.mpr ht)]

lemma speeds (ht : g.T ≤ t) :
    lengthAt f t * ‖pair (deriv f t)‖^2 ≤ q ∧ lengthAt f t * ‖pair (deriv f t)‖ ≤ a := by
  have hk := h.speed t ht
  have hr : 0 ≤ lengthAt f t := norm_nonneg _
  refine ⟨hk,le_of_sq_le_sq ?_ h.positive⟩
  rw [mul_pow,sq (lengthAt _ _),mul_assoc]
  exact (mul_le_mul (g.tail.short _ ht).le hk (by positivity) g.tail.pos.le).trans h.radius

end Data

end Tidal.Shear

end ThreeBody.Space
