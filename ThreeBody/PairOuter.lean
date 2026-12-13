module

public import ThreeBody.PairPower

/-! # Acceleration of the third body relative to the center of the pair -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.EndGap
open ThreeBody.Uniform Cut
variable {M : Masses} {x y a b c h r p v k T S t u d q n : ℝ} {P : Cut.Track} {Y Z : ℝ → ℝ}

def centerGap (M : Masses) (P : Cut.Track) (t : ℝ) := P.r t - share M * gap P t

def centerSpeed (M : Masses) (P : Cut.Track) (t : ℝ) :=
  -P.v t / √(P.r t) + share M * inward P t

def outerField (M : Masses) (x y : ℝ) :=
  M.G * M.total * ((1-share M) + share M / (1-x)^2) / y^2

lemma outer_eq (M : Masses) (hx : x ∈ Ioo (0:ℝ) 1) (hr : 0 < r) (hd : 0 < d) :
    -g M x / r^2 + share M * (pull M x / (r*x)^2) =
    -(d^2) * outerField M x (d*r) := by
  have := hx.1
  have := sub_pos.mpr hx.2
  have := add_pos M.h₁ M.h₂
  unfold g share pull pairGM thirdGM outerField share Masses.total
  field_simp
  ring

namespace EndFall
variable (H : EndFall M h T P)
include H

lemma span_accel (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun u => -P.v u / √(P.r u)) (-g M (P.x t) / P.r t ^ 2) t := by
  have hr := H.rp _ ht
  have hs := sqrt_pos.mpr hr
  convert! (H.dv _ ht).neg.div (H.root ht) hs.ne' using 1
  simp only [H.freq _ ht,Pi.neg_apply]
  field_simp
  rw [sq_sqrt hr.le]
  ring

lemma center_deriv (ht : t ∈ Icc 0 T) :
    HasDerivAt (centerGap M P) (centerSpeed M P t) t := by
  convert! (H.dr _ ht).sub ((H.da ht).const_mul (share M)) using 1
  unfold centerSpeed
  ring

lemma center_accel (ht : t ∈ Icc 0 T) :
    HasDerivAt (centerSpeed M P)
      (-(P.x 0 ^ 2) * outerField M (P.x t) (normalized P t)) t := by
  rw [normalized,← outer_eq M (H.inside _ ht) (H.rp _ ht) H.small]
  exact (H.span_accel ht).add ((H.du ht).const_mul (share M))

lemma center_rest : centerSpeed M P 0 = 0 := by simp [centerSpeed,H.still,H.rest,inward]

/-- Exact displacement with a single acceleration sampled strictly before
the endpoint. The apparent singularity from the close gap has cancelled. -/
theorem displacement (ht : t ∈ Ioc 0 T) :
    ∃ u ∈ Ioo 0 t, centerGap M P 0 - centerGap M P t =
      P.x 0 ^ 2 * outerField M (P.x u) (normalized P u) * t^2 / 2 := by
  let f (u : ℝ) := centerGap M P u + (t-u) * centerSpeed M P u
  let q (u : ℝ) := t*u - u^2 / 2
  have hi : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hf (u) (hu : u ∈ Icc 0 t) :
      HasDerivAt f ((t-u) * (-(P.x 0 ^ 2) * outerField M (P.x u) (normalized P u))) u := by
    convert! (H.center_deriv (hi hu)).add (((hasDerivAt_id' u).const_sub t).mul
      (H.center_accel (hi hu))) using 1
    ring
  have hq (u : ℝ) : HasDerivAt q (t-u) u := by
    convert! ((hasDerivAt_id' u).const_mul t).sub (((hasDerivAt_id' u).pow 2).div_const 2) using 1
    ring
  obtain ⟨u,hu,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f
    (fun u => (t-u) * (-(P.x 0 ^ 2) * outerField M (P.x u) (normalized P u)))
    ht.1 (fun u h => (hf u h).continuousAt.continuousWithinAt)
    (fun u h => hf u (Ioo_subset_Icc_self h)) q (fun u => t-u)
    (fun u _ => (hq u).continuousAt.continuousWithinAt) (fun u _ => hq u)
  refine ⟨u,hu,?_⟩
  simp only [q,f,H.center_rest,mul_zero,sub_self,zero_mul,add_zero] at he
  apply mul_left_cancel₀ (sub_pos.mpr hu.2).ne'
  linear_combination he

end EndFall

end ThreeBody.Release.EndGap
