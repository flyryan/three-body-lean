module

public import Ephem.Forecast

@[expose] public section
noncomputable section
namespace Ephem

open Set Filter Real
open scoped Topology RealInnerProductSpace
open ThreeBody ThreeBody.Space ThreeBody.Space.Tidal ThreeBody.Space.Tidal.Passage
open ThreeBody.Space.Tidal.Scattering ThreeBody.Space.Burrau
open ThreeBody.Release
variable {M : Masses} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {D : Set ℝ} {X Y:ℝ→E} {x y W:E}
  {a b c d e k s t T R u v l h S r : ℝ}
variable {B:Bounds M} {U A H p q m n w j ρ τ σ γ : ℝ}
open Flyout (left right left_pos right_pos)

open Seven (masses)
open Search (realize point)

def cycle : ℝ:=1079*(2*π)

lemma jump (x:ℝ) : mean p q (cycle-x) =
    cycle-x+(1-cos x)*p+sin x*q:=by
  have h:cycle-x= -x+((1079:ℕ):ℝ)*(2*π):=by rw [cycle];push_cast;ring
  rw [mean,sine,show cos (cycle-x)=cos x by rw [h,cos_add_nat_mul_two_pi,Real.cos_neg],
    show sin (cycle-x)= -sin x by rw [h,sin_add_nat_mul_two_pi,Real.sin_neg]]
  ring

lemma left_1000 (e:Inputs p q):
    mean p q (cycle-0.43)<7.305105*(1000-72)-0.165:=by
  have a:=one_sub_sq_div_two_le_cos (x:=(0.43:ℝ))
  have b:=abs_le.mp (Real.sin_bound (by norm_num : |(0.43:ℝ)|≤1))
  norm_num at b
  have l:sin 0.43≥0.416:=by linarith only [b.1]
  have d:=mul_le_mul (show 1-cos 0.43≤0.093 by linarith only [a]) e.initialS.2
    (by linarith only [e.initialS.1]) (by norm_num)
  have u:=mul_le_mul l (show 0.5726028≤ -q by linarith only [e.initialC.2])
    (by norm_num) (le_trans (by norm_num) l)
  rw [jump,cycle]
  linarith only [pi_lt_d20,d,u]

lemma right_1000 (e:Inputs p q):
    7.305105*(1000-72)+0.165 < mean p q (cycle-0.16):=by
  have a:=sub_nonneg.mpr (cos_le_one 0.16)
  have g:=mul_nonneg a (show 0≤p by linarith only [e.initialS.1])
  have u:=mul_le_mul (sin_le (x:=(0.16:ℝ)) (by norm_num))
    (show -q≤0.5726031 by linarith only [e.initialC.1]) (by linarith only [e.initialC.2])
    (by norm_num)
  rw [jump,cycle]
  linarith only [pi_gt_d20,g,u]

lemma mid_radius (e:Inputs p q) (w:ℝ) (hw:w∈Icc (cycle-0.43) (cycle-0.16)) :
    1.173 ≤radius p q w ∧ radius p q w≤1.451:=by
  let x:=cycle-w
  have hx:0.16≤x:=by change 0.16≤cycle-w;linarith only [hw.2]
  have hy:x≤0.43:=by change cycle-w≤0.43;linarith only [hw.1]
  have hp:0≤x:=le_trans (by norm_num) hx
  have c:0.9075≤cos x:=by
    linarith only [one_sub_sq_div_two_le_cos (x:=x),pow_le_pow_left₀ hp hy 2]
  have s:0.153≤sin x:=by
    have v:=abs_le.mp (Real.sin_bound (by rw [abs_of_nonneg hp];linarith only [hy] : |x|≤1))
    rw [abs_of_nonneg hp] at v
    have l:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hy 2) hp
    linarith only [v.1,l,hx,pow_le_pow_left₀ hp hy 5]
  have z:w= -x+((1079:ℕ):ℝ)*(2*π):=by unfold x cycle;push_cast;ring
  rw [radius,cosine,z,cos_add_nat_mul_two_pi,sin_add_nat_mul_two_pi,
    Real.sin_neg,Real.cos_neg,neg_neg]
  have hs:0≤sin x:=le_trans (by norm_num) s
  have hc:0≤cos x:=le_trans (by norm_num) c
  have q₀:0.5726028 ≤ -q:=by linarith only [e.initialC.2]
  have q₁: -q ≤ 0.5726031:=by linarith only [e.initialC.1]
  constructor
  · have l:=mul_le_mul ((sin_le hp).trans hy) e.initialS.2
      (by linarith only [e.initialS.1]) (by norm_num)
    linarith only [l,mul_le_mul c q₀ (by norm_num) hc]
  have l:=mul_le_mul (cos_le_one x) q₁ (le_trans (by norm_num) q₀) zero_le_one
  linarith only [l,mul_le_mul s e.initialS.1 (by norm_num) hs]

theorem round_date (e:Inputs p q) (g:DataAt p q 1000 r):r∈Ioo 0.647 0.803:=by
  have z:=Readout.bracket g (left_1000 e) (right_1000 e) (mid_radius e)
  constructor <;> linarith only [z.1,z.2]

end Ephem
