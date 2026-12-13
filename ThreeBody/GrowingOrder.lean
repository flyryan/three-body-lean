module

public import ThreeBody.GrowingTube

/-! # Which body is in the middle and when the expanding example lines up -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

namespace Growing
open Scalene (Plane xy)
variable {P : Bodies Plane}

def Between (P : Bodies Plane) :=
  ∃ k : ℝ, 0 < k ∧ P.2.2-P.1 = k • (P.1-P.2.1)

lemma order_on_line (hl : lineup P) (ha : P.2.1 0 < P.1 0) (hb : P.1 0 < P.2.2 0) :
    Between P := by
  obtain ⟨u,a,b,h₁,h₂⟩ := hl
  have ha' : a * u 0 < 0 := by
    have h := congrArg (fun p : Plane => p 0) h₁
    change P.2.1 0-P.1 0 = a*u 0 at h
    linarith only [ha,h]
  have h : a ≠ 0 := left_ne_zero_of_mul (ne_of_lt ha')
  have hv : P.2.2-P.1 = (a+b) • u := by rw [← gap_sum,h₁,h₂,add_smul]
  have hb' : 0 < (a+b)*u 0 := by
    have hh := congrArg (fun p : Plane => p 0) hv
    change P.2.2 0-P.1 0 = (a+b)*u 0 at hh
    linarith only [hb,hh]
  refine ⟨(a+b)/(-a),?_,?_⟩
  · have hu := right_ne_zero_of_mul (ne_of_lt ha')
    rw [← mul_div_mul_right _ _ hu,neg_mul]
    exact div_pos hb' (neg_pos.mpr ha')
  rw [hv,← neg_sub P.2.1 P.1,show P.2.1-P.1 = a • u from h₁,← neg_smul,smul_smul,
    div_mul_cancel₀ _ (neg_ne_zero.mpr h)]

lemma heights (hm : Between P) (ha : P.2.1 1 < 1/200) (hb : P.2.2 1 < 1/200) :
    P.1 1 < 1/200 := by
  obtain ⟨k,hk,h⟩ := hm
  have hh := congrArg (fun p : Plane => p 1) h
  change P.2.2 1 - P.1 1 = k*(P.1 1-P.2.1 1) at hh
  by_contra! h'
  have hw := mul_pos hk (sub_pos.mpr (ha.trans_le h'))
  linarith only [hw,hh,hb,h']

lemma coordinates {x y : Plane} (h : ‖x-y‖ < 1/200) (i : Fin 2) :
    -(1/200) < x i-y i ∧ x i-y i < 1/200 := by
  have hh := (PiLp.norm_apply_le (x-y) i).trans_lt h
  rw [Real.norm_eq_abs] at hh
  exact abs_lt.mp hh

theorem order_time (ht : 0 < t) (h : ‖P-track t‖ < 1/200) (hl : lineup P) :
    Between P ∧ 1199/1200 < t := by
  simp only [Prod.norm_def,max_lt_iff,Prod.fst_sub,Prod.snd_sub] at h
  have hx := coordinates h.1 0
  have hy := coordinates h.2.1 0
  have hz := coordinates h.2.2 0
  have hu := coordinates h.1 1
  have hv := coordinates h.2.1 1
  have hw := coordinates h.2.2 1
  norm_num [track,coast,startQ,startV,xy] at hx hy hz hu hv hw
  have hm := order_on_line hl (by linarith only [ht,hx.1,hy.2])
    (by linarith only [ht,hx.2,hz.1])
  have hc := heights hm hv.2 hw.2
  exact ⟨hm,by linarith only [hc,hu.1]⟩

end Growing

end ThreeBody.Release
