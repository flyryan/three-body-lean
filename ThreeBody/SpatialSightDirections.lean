module

public import ThreeBody.SpatialSightWidth

/-! # Limiting sight lines from both members of the binary -/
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
lemma normal (hw : 0 < ‖W‖) : ‖unitEdge W‖ = 1 := by
  rw [unitEdge,norm_smul_of_nonneg (inv_pos.mpr hw).le,inv_mul_cancel₀ hw.ne']

lemma forward (hw : 0 < ‖W‖) : ⟪unitEdge W,W⟫ = ‖W‖ := by
  rw [unitEdge,real_inner_smul_left,real_inner_self_eq_norm_sq]
  field_simp

lemma directions {F : ℝ → E} (h : Tendsto (fun t => t⁻¹ • F t) atTop (𝓝 W))
    (hw : 0 < ‖W‖) :
    Tendsto (fun t => unitEdge (F t)) atTop (𝓝 (unitEdge W)) ∧
      ∀ᶠ t in atTop, 0 < ‖F t‖ := by
  refine ⟨((h.norm.inv₀ hw.ne').smul h).congr' ?_,?_⟩
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [unitEdge,norm_smul_of_nonneg (inv_pos.mpr ht).le,mul_inv_rev,inv_inv,smul_smul,
      mul_assoc,mul_inv_cancel₀ ht.ne',mul_one]
  filter_upwards [h.norm.eventually (lt_mem_nhds hw)] with t ht
  by_contra! hn
  have hz := norm_le_zero_iff.mp hn
  rw [hz,smul_zero,norm_zero] at ht
  exact ht.false

variable {i : Side}
variable (g : Comparison M f X Y W T)
include g

lemma points (hs : ∀ P, vector i P = Flyout.offset M P + k • pair P) :
    Tendsto (fun t => t⁻¹ • vector i (f t)) atTop (𝓝 W) := by
  have hr : Repeats f X :=
    ⟨continuous_iff_continuousAt.mpr (fun t => (g.law.velocity t).continuousAt),
      ⟨T,g.law.duration,fun t => (g.law.cycle t).1⟩,g.position⟩
  have hu := RadialPhase.limiting_ray (x:=jacobi M f)
    (g.active.mono fun _ ht => Flyout.offset_deriv M ht) g.speed
  have hh := hu.add ((Average.inner_scaled hr).const_smul k)
  rw [smul_zero,add_zero] at hh
  apply hh.congr'
  filter_upwards with t
  rw [hs,smul_add,smul_comm k]
  rfl

lemma velocities (hs : ∀ P, vector i P = Flyout.offset M P + k • pair P) :
    Tendsto (fun t => vector i (deriv f t) - (W+k • Y t)) atTop (𝓝 0) := by
  have hh := (g.speed.sub_const W).add (g.velocity.const_smul k)
  rw [sub_self,smul_zero,add_zero] at hh
  apply hh.congr'
  filter_upwards with t
  rw [hs,smul_sub]
  abel

end Tidal.Sight

end ThreeBody.Space
