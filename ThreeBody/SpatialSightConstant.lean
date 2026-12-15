module

public import ThreeBody.SpatialSightRates

/-! # A constant absolute line-of-sight rate has constant sign -/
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
lemma orthogonal {j : E} (hj : j ≠ 0) (hz : moment p j = 0)
    (hy : ⟪y,j⟫ = 0) : ⟪p,y⟫ = 0 := by
  have hh := cross_dot p y j
  rw [hz,inner_zero_left,hy,mul_zero,sub_zero] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hj))

variable {i : Side} (g : Comparison M f X Y W T)
include g

lemma area_pos : 0 < ‖moment (X 0) (Y 0)‖ := by
  obtain ⟨t,ht,hs⟩ := (Passage.apses g).1
  have hr := g.law.clear t
  have hv := (div_pos (gm_pos M) hr).trans_le hs
  have hp := norm_pos_iff.mpr (norm_ne_zero_iff.mp (sq_pos_iff.mp hv))
  rw [← Passage.same_moment g t,ht]
  exact mul_pos hr hp

lemma periodic (k : ℝ) : Function.Periodic (fun t => profileAt W (Y t) k) T := by
  intro t
  dsimp only
  rw [(g.law.cycle t).2]

lemma phase_rate (hs : ∀ P, vector i P = Flyout.offset M P + k • pair P) (t : ℝ) :
    Tendsto (fun n : ℕ => change f i (t+n • T)) atTop (𝓝 (profileAt W (Y t) k)) :=
  Passage.at_phase (periodic g k) g.law.duration t (approximation g hs)

lemma constant_absolute (hk : k ≠ 0) (h : ∀ t, |profileAt W (Y t) k| = c) :
    moment (unitEdge W) (moment (X 0) (Y 0)) = 0 := by
  obtain ⟨s,hs⟩ := crosses_zero g (unitEdge W)
  have hh : profileAt W (Y s) k = ‖W‖ := by rw [profileAt,hs,mul_zero,add_zero]
  have hx := h s
  rw [hh,abs_of_pos g.leaving] at hx
  subst c
  apply constant_projection g (c:=0)
  intro t
  have hp : 0 ≤ profileAt W (Y t) k := by
    by_contra! hn
    have hc : Continuous (fun u => profileAt W (Y u) k) := by
      have hy := continuous_iff_continuousAt.mpr (fun u => (g.law.force u).continuousAt)
      unfold profileAt
      fun_prop
    obtain ⟨u,hu⟩ := intermediate_value_univ t s hc (show (0:ℝ) ∈
      Icc (profileAt W (Y t) k) (profileAt W (Y s) k) from ⟨hn.le,hh.symm ▸ g.leaving.le⟩)
    change profileAt W (Y u) k = 0 at hu
    have he := h u
    rw [hu,abs_zero] at he
    exact g.leaving.ne he
  have he := h t
  rw [abs_of_nonneg hp,profileAt,add_eq_left] at he
  exact (mul_eq_zero.mp he).resolve_left hk

end Tidal.Sight

end ThreeBody.Space
