module

public import Bravo.High

@[expose] public section
noncomputable section
namespace Bravo
open Set Filter Real
open scoped Topology RealInnerProductSpace
open ThreeBody ThreeBody.Space ThreeBody.Space.Tidal ThreeBody.Space.Tidal.Passage
open ThreeBody.Space.Tidal.Scattering ThreeBody.Space.Burrau
open ThreeBody.Release
open Ephem
open Newton.Pythagoras
open Search (realize point)
open Flyout (left right left_pos right_pos)
variable {M : Masses} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {D : Set ℝ} {X Y:ℝ→E} {x y W:E}
  {a b c d e k s t T R u v l h S r : ℝ}
variable {B:Bounds M} {U A H p q m n w j ρ τ σ γ : ℝ}
lemma low102 (s:Signal p q) (g:Observation p q 102.11 r):r<5.1:=by
  have a:=s.trough 4
  have h: |0.7921*(102.11-67)-(mark 4+π+p)| ≤ 0.0037:=by
    rw [mark,abs_le]
    push_cast
    constructor <;> linarith only [s.initialS.1,s.initialS.2,pi_gt_d20,pi_lt_d20]
  have e:sin 1.31≥0:=Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [pi_gt_d20])
  have j:=arc g a.1 a.2.2 e (by linarith [pi_gt_d20])
    (by linarith only [h,sin_le_one (1.31:ℝ)]) (v:=0.25) (w:=1)
  have z:=arc_pos (by norm_num: (0:ℝ)≤0.26) (by norm_num)
    (by linarith [pi_gt_d20]: (1.31:ℝ)≤π/2-0.26) (by norm_num)
  have y:=j (by
    intro b hb hb'
    have t:0.257≤b:=by linarith only [hb,z]
    have c:0≤cosine p q (mark 4+π):=le_trans (by norm_num) a.2.1
    exact ⟨le_trans (by norm_num) (mul_le_mul t a.2.1 (by norm_num) (by linarith only [t])),
      (mul_le_of_le_one_left c hb').trans (a.2.2.trans (by norm_num))⟩)
  linarith only [y.2]

lemma low197 (s:Signal p q) (g:Observation p q 197.30 r):r<8.7:=by
  have a:=s.trough 16
  have h: |0.7921*(197.30-67)-(mark 16+π+p)| ≤ 0.0019:=by
    rw [mark,abs_le]
    push_cast
    constructor <;> linarith only [s.initialS.1,s.initialS.2,pi_gt_d20,pi_lt_d20]
  have e:sin 1.885≥0:=Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [pi_gt_d20])
  have y:sin 1.885≤0.953:=by
    have k:=cos_le_cos_of_nonneg_of_le_pi (show (0:ℝ)≤0.31 by norm_num)
      (show 1.885-π/2≤π by linarith [pi_gt_d20]) (by linarith [pi_lt_d20])
    rw [Real.cos_sub_pi_div_two] at k
    have z:=abs_le.mp (Real.cos_bound (show |(0.31:ℝ)|≤1 by norm_num))
    norm_num at z
    linarith only [k,z.2]
  have j:=arc g a.1 a.2.2 e (by linarith [pi_gt_d20])
    (by linarith only [h,y]) (v:= -0.315) (w:=1)
  have z:=arc_neg (show π/2≤1.885 by linarith [pi_lt_d20])
  have k:=j (by
    intro b hb hb'
    have t:-0.315≤b:=by linarith only [hb,z,pi_gt_d20]
    have c:0≤cosine p q (mark 16+π):=le_trans (by norm_num) a.2.1
    exact ⟨le_trans (by linarith only [a.2.2]) (mul_le_mul_of_nonneg_right t c),
      (mul_le_of_le_one_left c hb').trans (a.2.2.trans (by norm_num))⟩)
  linarith only [k.2]

lemma high200 (s:Signal p q) (g:Observation p q 200 r):9<r:=by
  have a:=s.peak 17
  have h: |0.7921*(200-67)-(mark 17+p)| ≤ 1.005:=by
    rw [mark,abs_le]
    push_cast
    constructor <;> linarith only [s.initialS.1,s.initialS.2,pi_gt_d20,pi_lt_d20]
  have e:0.879≤sin 1.08:=by
    have k:=Real.one_sub_sq_div_two_le_cos (x:=π/2-1.08)
    rw [Real.cos_pi_div_two_sub] at k
    have t:=pow_le_pow_left₀ (by linarith [pi_gt_d20]:0≤π/2-1.08)
      (by linarith [pi_lt_d20]:π/2-1.08≤0.491) 2
    linarith only [t,k]
  have j:=arc g a.1 a.2.2 (le_trans (by norm_num) e) (by linarith [pi_gt_d20])
    (by linarith only [h,e]) (v:= -1) (w:= -0.468)
  have z:=arc_pos (by norm_num: (0:ℝ)≤0.49) (by norm_num)
    (by linarith [pi_gt_d20]: (1.08:ℝ)≤π/2-0.49) (by norm_num)
  have y:=j (by
    intro b hb hb'
    have t:0.47≤b:=by linarith only [hb,z]
    have c:cosine p q (mark 17)≤0:=a.2.2.trans (by norm_num)
    constructor
    · have v:=mul_le_mul_of_nonpos_right hb' c
      linarith only [v,a.2.1]
    · have v:=mul_le_mul_of_nonpos_right t c
      linarith only [v,a.2.2])
  linarith only [y.1]

end Bravo
