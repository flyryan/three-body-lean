module

public import ThreeBody.SpatialFourthSign

/-! # A different axial mass ratio forces the opposite sign -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A B w : E} {e h ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {l v z : ℝ}


namespace Axial

/-- Common data after resolving the energy sign. The alternative
orientation need not itself be axial. -/
structure Comparison (M N : Masses) (x d y w : E) : Prop where
  actual : 0 < ‖x‖
  alternative : 0 < ‖y‖
  same : signature M=signature N
  code : marker M=marker N
  axis : aspect x d=2
  bound : aspect y w ≤ 2
  tilt : contrast M 2=contrast N (aspect y w)
  direction : signed M x d=signed N y w

namespace Comparison
variable (z₀ : Comparison M N x d y w)
include z₀

lemma at_most : ratioOf N ≤ ratioOf M := by
  have hm := ratio_pos M
  have hn := ratio_pos N
  have hi := z₀.tilt
  rw [contrast,contrast,div_eq_div_iff (by positivity) (by positivity)] at hi
  linarith only [hi,mul_le_mul_of_nonneg_right z₀.bound (by positivity : 0 ≤ 1+ratioOf M)]

lemma relation (hl : 1+ratioOf M=(1+l)*(1+ratioOf N)) :
    aspect y w*(1+l)=2 := by
  have hi := z₀.tilt
  have hm := ratio_pos M
  have hn := ratio_pos N
  rw [contrast,contrast,div_eq_div_iff (by positivity) (by positivity),hl] at hi
  apply mul_right_cancel₀ (by positivity : 1+ratioOf N≠0)
  linarith only [hi]

lemma equality (hl : 1+ratioOf M=(1+l)*(1+ratioOf N))
    (hv : v=weight N/weight M) :
    v^2*imbalance N^2*gain l=27*(1+l)*imbalance M^2 := by
  have hi := gain_formula hl z₀.tilt
  rw [←z₀.direction,true_size z₀.axis] at hi
  rw [hv,div_pow,div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_eq_iff (pow_pos (weight_pos M) 2).ne']
  linarith only [hi]

lemma obstruction (hd : ratioOf N < ratioOf M)
    (hl : l=(ratioOf M-ratioOf N)/(1+ratioOf N))
    (hv : v=weight N/weight M) : Ambiguous.Failure (ratioOf M) v l := by
  have hn := ratio_pos N
  have hm := ratio_pos M
  have hp : 0<l := hl.symm ▸ div_pos (sub_pos.mpr hd) (by positivity)
  have hq : 1+ratioOf M=(1+l)*(1+ratioOf N) := by rw [hl];field_simp;ring
  have ht : 0<v := hv.symm ▸ div_pos (weight_pos N) (weight_pos M)
  have hw : ratioOf M*(1-v^3)=l := by rw [hv,hl,passage z₀.same z₀.code]
  have hu : v < 1 := by
    by_contra! he
    have hh := mul_nonpos_of_nonneg_of_nonpos hm.le (sub_nonpos.mpr (one_le_pow₀ he (n:=3)))
    linarith only [hw,hh,hp]
  have hf := z₀.equality hq hv
  have hg : 27*(1+l) < v^2*gain l := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg (imbalance N))
    have hr := small_pair hd z₀.same z₀.code
    linarith only [hf,mul_lt_mul_of_pos_left hr (by positivity : (0:ℝ)<27*(1+l))]
  have hb := hg.trans_le (mul_le_of_le_one_left (gain_nonneg hp.le) (pow_le_one₀ ht.le hu.le))
  rw [Axial.expansion] at hb
  have hh : 3 < l := by
    by_contra! he
    have hs : l^2≤9 := by nlinarith
    linarith only [hb,hp,mul_le_mul_of_nonneg_right hs hp.le]
  exact ⟨hm,ht,hu,hw,hh,hg⟩

theorem opposite (hd : ratioOf N < ratioOf M) :
    0 < quartic M x d ∧ quartic N y w < 0 := by
  have hf := z₀.obstruction hd rfl rfl
  have hn := ratio_pos N
  exact ⟨on_axis M z₀.actual z₀.axis,
    tilted N z₀.alternative hf.small (z₀.relation (by field_simp;ring))⟩

theorem determine (h : quartic M x d=quartic N y w) : ratioOf M=ratioOf N := by
  symm
  apply z₀.at_most.eq_or_lt.resolve_right
  intro hd
  have hh := z₀.opposite hd
  exact (hh.2.trans hh.1).ne' h

end Comparison
end Axial

end ThreeBody.Space.Tidal.LongRange.Impact
