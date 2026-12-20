module

public import Ephem.Pivot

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

lemma close_cos (h:Disk p q) (hx:|sine p q u|≤a) (hw:|w-u|≤d):
    |cosine p q w-cosine p q u| ≤ d^2/2+d*a:=by
  have hal: |cosine p q u|≤1:=by
    have y:=h.rotate u
    unfold Disk at y
    apply le_of_sq_le_sq _ zero_le_one
    rw [sq_abs]
    linarith only [y,sq_nonneg (sine p q u)]
  have he:|cos (w-u)-1|≤d^2/2:=by
    rw [abs_le]
    have e:=pow_le_pow_left₀ (abs_nonneg _) hw 2
    rw [sq_abs] at e
    constructor
    · linarith only [e,one_sub_sq_div_two_le_cos (x:=w-u)]
    · linarith only [cos_le_one (w-u),sq_nonneg d]
  rw [show cosine p q w-cosine p q u =
    (cos (w-u)-1)*cosine p q u - sin (w-u)*sine p q u by
      have m:=cosine_add p q u (w-u)
      rw [show u+(w-u)=w by ring] at m
      rw [m];ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hal).trans he)
    (mul_le_mul (abs_sin_le_abs.trans hw) hx (abs_nonneg _) ((abs_nonneg _).trans hw))

lemma mean_plus (hs: |sine p q u|≤a) (hc:cosine p q u≤c) (hd:0≤sin d):
    u+p+(d-c*sin d)-a ≤mean p q (u+d) ∧
    mean p q (u-d) ≤ u+p-(d-c*sin d)+a:=by
  have hx:=abs_le.mp (show |cos d*sine p q u|≤a by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans hs)
  rw [mean,mean,sine_add,sub_eq_add_neg u d,sine_add,Real.sin_neg,Real.cos_neg]
  constructor <;> linarith only [hx.1,hx.2,mul_le_mul_of_nonneg_right hc hd]

theorem Readout.near (g:Readout k p q m σ ρ l h r)
    (hs: |sine p q u|≤a) (hc:cosine p q u∈Icc b c)
    (hd:0≤sin d) (hx:|m-(u+p)|+σ+a < d-c*sin d):
    k*(1-c-(d^2/2+d*a)-ρ)≤h*r ∧ l*r≤k*(1-b+(d^2/2+d*a)+ρ):=by
  have z:=abs_le.mp (le_refl |m-(u+p)|)
  have w:=mean_plus hs hc.2 hd
  apply g.bracket (a:=u-d) (b:=u+d)
  · linarith only [hx,z.1,w.2]
  · linarith only [hx,z.2,w.1]
  intro v hv
  have y:=abs_le.mp (close_cos g.ellipse hs
    (show |v-u|≤d from abs_le.mpr ⟨by linarith only [hv.1],by linarith only [hv.2]⟩))
  unfold radius
  constructor <;> linarith only [y.1,y.2,hc.1,hc.2]

end Ephem
