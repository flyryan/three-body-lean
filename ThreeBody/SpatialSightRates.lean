module

public import ThreeBody.SpatialSightDirections

/-! # The derivative of each long distance approaches a periodic function -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Sight
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open RadialPhase (Linear Repeats profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

open Flyout (left right)

open RadialPhase (Clock instant lenz pairing)
open Average (minima minima_top at_minima)
variable {m : ℕ}

open ThreeBody.Space.Tidal.Passage (Comparison Side distance vector rate)
open Beyond (ratio)
variable {X Y : ℝ → E} {p q : E}
/-- Signed derivative of an actual distance, positive when it increases. -/
def change (f : ℝ → Triple3) (i : Side) := deriv (distance f i)

def profileAt (W y : E) (k : ℝ) := ‖W‖ + k*⟪unitEdge W,y⟫

lemma formula (i : Side) (h : HasDerivAt f (deriv f t) t)
    (hp : 0 < ‖vector i (f t)‖) :
    change f i t = ⟪unitEdge (vector i (f t)),vector i (deriv f t)⟫ := by
  unfold change distance
  have hh := Newton.Transport.length_deriv (Passage.derivative i h) hp
  exact hh.deriv.trans (by rw [unitEdge,real_inner_smul_left,div_eq_inv_mul])

variable {i : Side}
variable (g : Comparison M f X Y W T)
include g

lemma direction_error (hs : ∀ P, vector i P = Flyout.offset M P + k • pair P) :
    Tendsto (fun t => ⟪unitEdge (vector i (f t))-unitEdge W,vector i (deriv f t)⟫)
      atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := Passage.bounded g i
  have hh := (((directions (points g hs) g.leaving).1.sub_const (unitEdge W)).norm).mul_const B
  rw [sub_self,norm_zero,zero_mul] at hh
  refine squeeze_zero_norm' ?_ hh
  filter_upwards [g.active,hB] with t ht hu
  rw [Real.norm_eq_abs]
  rw [rate,(Passage.derivative i ht).deriv] at hu
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _))

theorem approximation (hs : ∀ P, vector i P = Flyout.offset M P + k • pair P) :
    Tendsto (fun t => change f i t - profileAt W (Y t) k) atTop (𝓝 0) := by
  have hv : Tendsto (fun t => ⟪unitEdge W,vector i (deriv f t) - (W+k • Y t)⟫) atTop
      (𝓝 ⟪unitEdge W,(0:E)⟫) :=
    (tendsto_const_nhds (x:=unitEdge W)).inner (velocities g hs)
  have hh := (direction_error g hs).add hv
  rw [inner_zero_right,add_zero] at hh
  apply hh.congr'
  filter_upwards [g.active,(directions (points g hs) g.leaving).2] with t ht hp
  rw [formula _ ht hp,profileAt,inner_sub_left,inner_sub_right,inner_add_right,
    forward g.leaving,real_inner_smul_right]
  abel

end Tidal.Sight

end ThreeBody.Space
