module

public import ThreeBody.SpatialFourthNormalize

/-! # A global mass-ratio comparison with nonnegative fourth angular polynomial -/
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

def factor (M : Masses) := weight M^4*share M*(1-3*share M)

lemma factor_pos (M : Masses) : 0<factor M :=
  mul_pos (mul_pos (pow_pos (weight_pos M) _) (share_pos M)) (share_small M)

lemma factor_limit (hs : signature M=signature N) (hc : marker M=marker N)
    (hd : ratioOf N < ratioOf M)
    (hl : l=(ratioOf M-ratioOf N)/(1+ratioOf N)) :
    factor N < factor M*(1+l) := by
  let v := weight N/weight M
  have hv : 0<v := div_pos (weight_pos N) (weight_pos M)
  have hn := ratio_pos N
  have hm := ratio_pos M
  have hp : 0<l := hl.symm ▸ div_pos (sub_pos.mpr hd) (by positivity)
  have hw : ratioOf M*(1-v^3)=l := (passage hs hc).trans hl.symm
  have hu : v < 1 := by
    by_contra! he
    have hh := mul_nonpos_of_nonneg_of_nonpos hm.le (sub_nonpos.mpr (one_le_pow₀ he (n:=3)))
    linarith only [hw,hh,hp]
  have hh : weight N=v*weight M := (div_mul_cancel₀ _ (weight_pos M).ne').symm
  have he : v^2*share N=share M*(1+l) := by rw [hl];exact share_transform hs hc
  have hS := small_pair hd hs hc
  rw [imbalance_sq,imbalance_sq] at hS
  have hn' : (1-3*share N)*v^2 < 1-3*share M :=
    lt_of_le_of_lt (mul_le_of_le_one_right (share_small N).le (pow_le_one₀ hv.le hu.le))
      (by linarith only [hS])
  have hg : factor N = weight M^4 * share M*(1+l)*((1-3*share N)*v^2) := by
    rw [factor,hh]
    linear_combination v^2*weight M^4*(1-3*share N)*he
  have hr := mul_pos (pow_pos (weight_pos M) 4) (share_pos M)
  rw [hg,factor]
  exact (mul_lt_mul_of_pos_left hn' (mul_pos hr (by positivity))).trans_eq (by ring)

lemma compare_fourth (hs : signature M=signature N) (hc : marker M=marker N)
    (hd : ratioOf N < ratioOf M) (ht : contrast M a=contrast N b)
    (h : factor M*fourth a=factor N*fourth b) : fourth b<0 := by
  let l := (ratioOf M-ratioOf N)/(1+ratioOf N)
  have hn := ratio_pos N
  have hm := ratio_pos M
  have hp : 0<l := div_pos (sub_pos.mpr hd) (by positivity)
  have hh : 1+ratioOf M=(1+l)*(1+ratioOf N) := by unfold l;field_simp;ring
  have ha : a=b*(1+l) := by
    rw [contrast,contrast,div_eq_div_iff (by positivity) (by positivity),hh] at ht
    apply mul_right_cancel₀ (by positivity : 1+ratioOf N≠0)
    linarith only [ht]
  by_contra! h₀
  have hx := mul_le_mul_of_nonneg_right (factor_limit hs hc hd rfl).le h₀
  have hy := mul_lt_mul_of_pos_left (transform ha hp) (factor_pos M)
  unfold l at hy
  linarith only [hx,hy,h]

theorem fourth_unique (hs : signature M=signature N) (hc : marker M=marker N)
    (ht : contrast M a=contrast N b) (h : factor M*fourth a=factor N*fourth b)
    (ha : 0≤fourth a) : ratioOf M=ratioOf N := by
  rcases lt_trichotomy (ratioOf M) (ratioOf N) with hl|he|hg
  · exact (ha.not_gt (compare_fourth hs.symm hc.symm hl ht.symm h.symm)).elim
  · exact he
  have hb := compare_fourth hs hc hg ht h
  exact ((mul_nonneg (factor_pos M).le ha).not_gt
    (h.trans_lt (mul_neg_of_pos_of_neg (factor_pos N) hb))).elim

end Axial

end ThreeBody.Space.Tidal.LongRange.Impact
