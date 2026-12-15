module

public import ThreeBody.SpatialKeplerEllipse

/-! # The mean anomaly and its strictly positive derivative -/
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

def F (u : ℝ) := turn l.first l.second u
def H (u : ℝ) := side l.first l.second u
def rise (u : ℝ) := turn l.p l.q u
def fall (u : ℝ) := side l.p l.q u

def ecc := √(l.p^2 + l.q^2)
def lower := 1-l.ecc
def mean (u : ℝ) := u - l.rise u
def factor (u : ℝ) := 1 - l.fall u

lemma basis (u : ℝ) : Frame (l.F u) (l.H u) (l.rise u) (l.fall u) := l.frame.turning _

lemma floor_pos : 0 < l.lower := by
  have he := l.regular
  rw [lower,sub_pos,ecc,Real.sqrt_lt' zero_lt_one,one_pow]
  exact he

lemma below (u : ℝ) : l.lower ≤ l.factor u := by
  apply sub_le_sub_left
  apply Real.le_sqrt_of_sq_le
  rw [←height_preserved l.p l.q u]
  exact le_add_of_nonneg_left (sq_nonneg _)

lemma positive (u : ℝ) : 0 < l.factor u := l.floor_pos.trans_le (l.below u)

lemma mean_rate (u : ℝ) : HasDerivAt l.mean (l.factor u) u :=
  (hasDerivAt_id' u).sub (turn_rate l.p l.q u)

lemma continuous : Continuous l.mean :=
  continuous_iff_continuousAt.mpr fun u => (l.mean_rate u).continuousAt

lemma strict : StrictMono l.mean := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(l.mean_rate t).deriv]
  exact l.positive t

lemma onto : Function.Surjective l.mean := by
  intro v
  have h : v ∈ Icc (l.mean (v-1)) (l.mean (v+1)) := by
    have a := (abs_le.mp (l.basis (v-1)).bounds.2.2.1).1
    have b := (abs_le.mp (l.basis (v+1)).bounds.2.2.1).2
    rw [mem_Icc,mean,mean]
    exact ⟨by linarith only [a],by linarith only [b]⟩
  obtain ⟨t,_,he⟩ := intermediate_value_Icc (by linarith : v-1 ≤ v+1)
    l.continuous.continuousOn h
  exact ⟨t,he⟩

lemma spread (h : s < t) : l.lower*(t-s) ≤ l.mean t - l.mean s := by
  obtain ⟨v,_,hv⟩ := exists_hasDerivAt_eq_slope _ l.factor h l.continuous.continuousOn
    (fun v _ => l.mean_rate v)
  exact (le_div_iff₀ (sub_pos.mpr h)).mp ((l.below v).trans hv.le)

lemma inverse_bound (u v : ℝ) : |u-v| ≤ |l.mean u-l.mean v|/l.lower := by
  rw [le_div_iff₀ l.floor_pos,mul_comm]
  rcases lt_trichotomy u v with h|h|h
  · rw [abs_sub_comm,abs_sub_comm (l.mean u),abs_of_pos (sub_pos.mpr h),
      abs_of_pos (sub_pos.mpr (l.strict h))]
    exact l.spread h
  · simp [h]
  rw [abs_of_pos (sub_pos.mpr h),abs_of_pos (sub_pos.mpr (l.strict h))]
  exact l.spread h

end Ellipse

end Tidal.Scattering

end ThreeBody.Space
