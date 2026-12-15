module

public import ThreeBody.SpatialTuneCurve

/-! # One zero of any sufficiently small perturbation of the identity with controlled slope -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Shooting.Slow
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt clearance Floor)
open RadialPhase (Leg Frequency Clock lenz pairing instant)
open Tilt (mass initial axis base normal)
variable {D D' : Set ℝ} {Q V P Z : Triple3} {f g : ℝ → Triple3}
  {x y w W U A B C : E} {L v l h θ : ℝ} {p q : ℝ}

structure Response (R : ℝ → ℝ) : Prop where
  shift : ∀ {k}, |k| ≤ 1/100 → |R k - k| ≤ 1/25000
  ratio : ∀ {k l}, |k| ≤ 1/100 → |l| ≤ 1/100 →
    |(R k-R l)-(k-l)| ≤ |k-l|/128

namespace Response
variable {R : ℝ → ℝ} (H : Response R)
include H

lemma growth (hk : |k| ≤ 1/100) (hl : |l| ≤ 1/100) (hm : l ≤ k) :
    127/128*(k-l) ≤ R k-R l ∧ R k-R l ≤ 129/128*(k-l) := by
  have he := H.ratio hk hl
  rw [abs_of_nonneg (sub_nonneg.mpr hm)] at he
  constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2]

lemma larger (hk : |k| ≤ 1/100) (hl : |l| ≤ 1/100) (hm : l < k) : R l < R k := by
  linarith only [hm,(H.growth hk hl hm.le).1]

lemma reflect (hk : |k| ≤ 1/100) (hl : |l| ≤ 1/100) (hm : R l < R k) : l < k := by
  by_contra! h
  linarith only [h,(H.growth hl hk h).1,hm]

lemma inj (hk : |k| ≤ 1/100) (hl : |l| ≤ 1/100) (he : R k = R l) : k = l := by
  have hh := H.ratio hk hl
  rw [he,sub_self,zero_sub,abs_neg] at hh
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith only [hh]))

lemma continuous : ContinuousOn R (Icc (-(1/100)) (1/100)) := by
  rw [Metric.continuousOn_iff]
  intro k hk ε he
  refine ⟨ε/2,by positivity,?_⟩
  intro l hl hd
  rw [Real.dist_eq] at hd ⊢
  have hh := H.ratio (abs_le.mpr hl) (abs_le.mpr hk)
  linarith only [hd,he,hh,abs_sub_abs_le_abs_sub (R l-R k) (l-k)]

theorem zero : ∃! k, |k| ≤ 1/100 ∧ R k = 0 := by
  have ha := (abs_le.mp (H.shift (k:=-(1/100)) (by norm_num))).2
  have hb := (abs_le.mp (H.shift (k:=1/100) (by norm_num))).1
  have h : (0:ℝ) ∈ Icc (R (-(1/100))) (R (1/100)) := by
    constructor <;> linarith only [ha,hb]
  obtain ⟨k,hk,he⟩ := intermediate_value_Icc (by norm_num) H.continuous h
  exact ⟨k,⟨abs_le.mpr hk,he⟩,fun _ hi => H.inj hi.1 (abs_le.mpr hk) (hi.2.trans he.symm)⟩

end Response

end Tidal.Shooting.Slow

end ThreeBody.Space
