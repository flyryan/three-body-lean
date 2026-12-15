module

public import ThreeBody.SpatialEscapeRate

/-! # Outward travel while the inequalities hold -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Endpoint
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R α β l m h γ : ℝ} {n i : ℕ}

open Flyout (left right left_pos right_pos outerMass outer_pos)
open Detection (rho innerRadius outerRadius positive_gravity)
open Ejection (separation radialSpeed radialAccel jacobi force Journey)

namespace Certificate

variable (c₀ : Certificate M e L f T)
include c₀

lemma length : 0 < L := (norm_nonneg _).trans_lt (Test.inside c₀)

lemma initial : Band M L (f T) := ⟨(Test.inside c₀).le,Test.outside c₀⟩

lemma speed : ∃ v : ℝ, 0 < v ∧ v^2 = score M L f T :=
  ⟨_,Real.sqrt_pos.mpr (Test.fast c₀),Real.sq_sqrt (Test.fast c₀).le⟩

lemma during (H : Flight M e D f) (hv : 0 < v) (hr : v^2 ≤ score M L f T)
    (ht : T ≤ t) (hd : Icc T t ⊆ D) (hz : ∀ s ∈ Icc T t, Band M L (f s)) :
    v < radialSpeed M f t ∧ score M L f T ≤ score M L f t := by
  have step (s : ℝ) (hs : s ∈ Icc T t)
      (hx : ∀ u ∈ Icc T s, 0 ≤ radialSpeed M f u) :
      v < radialSpeed M f s ∧ score M L f T ≤ score M L f s := by
    have hm : score M L f T ≤ score M L f s :=
      increase (p₀ := score M L f) hs.1 (fun u hu => by
        have he := Icc_subset_Icc_right hs.2 hu
        exact (hz u he).monotone_score H (hd he) (hx u hu))
    have hp := positive c₀.length.le (hz s hs).outside
    have he : v^2 < radialSpeed M f s ^2 :=
      (hr.trans hm).trans_lt (sub_lt_self _ (mul_pos (mul_pos two_pos (positive_gravity M)) hp))
    exact ⟨lt_of_not_ge (fun hn => he.not_ge
      (pow_le_pow_left₀ (hx _ (right_mem_Icc.mpr hs.1)) hn 2)),hm⟩
  apply step t (right_mem_Icc.mpr ht)
  intro s hs
  apply le_of_lt
  apply Bounds.Arc.strict_prefix (q:=radialSpeed M f) hs.1 (Test.out c₀).le
  · intro u hx
    have he := Icc_subset_Icc_right hs.2 hx
    exact ((hz u he).speed_rate H (hd he)).continuousAt
  exact fun u hx hy => hv.trans (step u (Icc_subset_Icc_right hs.2 hx) hy).1

lemma advance (H : Flight M e D f) (hv : 0 < v) (hr : v^2 ≤ score M L f T)
    (ht : T ≤ t) (hd : Icc T t ⊆ D) (hz : ∀ s ∈ Icc T t, Band M L (f s)) :
    rho M f T + v*(t-T) ≤ rho M f t := by
  have hh := increase (p₀:=fun s => rho M f s - v*s) ht fun s hs =>
    ⟨_,((hz s hs).distance_rate (H.laws _ (hd hs))).sub ((hasDerivAt_id' s).const_mul v),by
      rw [mul_one]
      have ha : Icc T s ⊆ Icc T t := Icc_subset_Icc_right hs.2
      exact sub_nonneg.mpr (c₀.during H hv hr hs.1 (ha.trans hd)
        (fun u hu => hz _ (ha hu))).1.le⟩
  linarith only [hh]

end Certificate

end Tidal.Endpoint

end ThreeBody.Space
