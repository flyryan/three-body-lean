module

public import ThreeBody.SpaceEarlyBalance

/-! # Control projected angular momentum by the transverse part of the tidal force. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
namespace Burrau
open Seven (masses initial)
namespace Early

variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S t s z u v a b c d r e k : ℝ}

open Newton.Transport

lemma perpendicular (x y : E) : 2*|⟪y,x⟫| * |det x y| ≤ ‖x‖^2 * ‖y‖^2 := by
  have h : ⟪y,x⟫^2 + (det x y)^2 ≤ ‖x‖^2 * ‖y‖^2 := by
    rw [dot3,norm3,norm3,det]
    linarith only [sq_nonneg (x 1*y 2 - x 2*y 1),sq_nonneg (x 0*y 2 - x 2*y 0)]
  have hb := sq_nonneg (|⟪y,x⟫|-|det x y|)
  rw [sub_sq,sq_abs,sq_abs] at hb
  linarith only [h,hb]

lemma variation_transverse (hd : 0 < d) (hy : d ≤ ‖y‖) (x : E) :
    |det x (variation y x)| ≤ (3/2)*‖x‖^2/d^3 := by
  have hpos := hd.trans_le hy
  have h : det x (variation y x) = -(3*⟪y,x⟫*det x y)/(‖y‖^5) := by
    simp only [variation,det,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  rw [h,abs_div,abs_neg,abs_mul,abs_mul,abs_of_pos (show (0:ℝ)<3 by norm_num),
    abs_of_pos (by positivity : 0 < ‖y‖^5)]
  refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity)
    (by positivity) (pow_le_pow_left₀ hd.le hy 3))
  field_simp
  linarith only [perpendicular x y]

lemma det_derivative {p : ℝ → E} (h : HasDerivAt p w s) (x : E) :
    HasDerivAt (fun t => det x (p t)) (det x w) s :=
  ((coord_deriv h 1).const_mul (x 0)).sub ((coord_deriv h 0).const_mul (x 1))

lemma unit_change {q : ℝ → ℝ}
    (hd : ∀ s ∈ Icc (0:ℝ) 1, ∃ v, HasDerivAt q v s ∧ |v| ≤ c) :
    |q 1 - q 0| ≤ c := by
  have h₁ : q 0 + c*0 ≤ q 1+c*1 := by
    apply increase (p₀ := fun t => q t+c*t) zero_le_one
    intro s hs
    obtain ⟨v,h,hv⟩ := hd s hs
    exact ⟨_,h.add ((hasDerivAt_id' s).const_mul c),by linarith only [(abs_le.mp hv).1]⟩
  have h₂ : c*0-q 0 ≤ c*1-q 1 := by
    apply increase (p₀ := fun t => c*t-q t) zero_le_one
    intro s hs
    obtain ⟨v,h,hv⟩ := hd s hs
    exact ⟨_,((hasDerivAt_id' s).const_mul c).sub h,by linarith only [(abs_le.mp hv).2]⟩
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

theorem transverse (hd : 0 < d) (h : ∀ s ∈ Icc (0:ℝ) 1, d ≤ ‖y+s • x‖) :
    |det x (pull (y+x)) - det x (pull y)| ≤ (3/2)*‖x‖^2/d^3 := by
  let q := fun s : ℝ => det x (pull (y+s • x))
  have he : |q 1 - q 0| ≤ (3/2)*‖x‖^2/d^3 := by
    apply unit_change
    intro s hs
    have hj : HasDerivAt (fun s : ℝ => y+s • x) x s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const x).const_add y
    exact ⟨_,det_derivative (deriv_pull hj (hd.trans_le (h s hs))) x,
      variation_transverse hd (h s hs) x⟩
  simpa only [q,one_smul,zero_smul,add_zero] using he


lemma Room.segment (h : Room P) (hs : s ∈ Icc (0:ℝ) 1) :
    ‖away P‖-2/3 ≤ ‖P.2.1-P.1+s • pair P‖ := by
  have hb : |s-5/9| ≤ 5/9 := by
    rw [abs_le]
    constructor <;> linarith [hs.1,hs.2]
  have hu := norm_sub_le ((s-5/9) • pair P) (P.2.1-P.1+s • pair P)
  have hx : (s-5/9) • pair P - (P.2.1-P.1+s • pair P) = away P := by
    unfold away pair
    module
  rw [hx,norm_smul,Real.norm_eq_abs] at hu
  linarith only [hu,mul_le_mul hb h.small (norm_nonneg _) (by norm_num)]

lemma Room.torque (h : Room P) (hs : ‖pair P‖ ≤ 9/8) :
    |turn P (masses.accel P)| ≤ (729/128)/(‖away P‖-2/3)^3 := by
  have hd : 0 < ‖away P‖-2/3 := by linarith [h.dist]
  have hq := transverse (x:=pair P) (y:=P.2.1-P.1) hd (fun _ hu => h.segment hu)
  rw [show P.2.1-P.1+pair P = P.2.2-P.1 by unfold pair; abel] at hq
  have he : turn P (masses.accel P) =
      3*(det (pair P) (pull (P.2.1-P.1))-det (pair P) (pull (P.2.2-P.1))) := by
    rw [spin_rate]
    simp only [tide,det,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
    ring
  rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3),abs_sub_comm]
  refine (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 3)).trans ?_
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [pow_le_pow_left₀ (norm_nonneg _) hs 2])
    (by positivity)

end Early

end Burrau

end ThreeBody.Space
