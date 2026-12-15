module

public import ThreeBody.SpaceFlyoutBounded

/-! # A continuous pair angular momentum even at an internal collision -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace BoundedPair
open Detection (outerRadius innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos)
open Ejection (separation jacobi radialSpeed radialAccel weight force Pass Law reserve Journey)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}
/-- Uniform squared-velocity allowance after multiplying by the pair length. -/
def allowance (M : Masses) (e B d : ℝ) :=
  (2*binding M + 2*(|e| + outerMass M*Detection.gravity M/d)*B)/innerMass M

lemma allowance_pos (M : Masses) (e : ℝ) (hB : 0 < B) (hd : 0 < d) :
    0 < allowance M e B d := by
  have ha := binding_pos M
  have hb := inner_pos M
  have hc := outer_pos M
  have hg := positive_gravity M
  unfold allowance
  positivity

lemma amount (H : Physical M e f t) (hd : 0 < d)
    (hs : d ≤ separation (f t)) (hb : innerRadius (f t) ≤ B) :
    innerRadius (f t) * ‖pair (deriv f t)‖^2 ≤ allowance M e B d := by
  have hp := inner_pos M
  have hg := positive_gravity M
  have hw := outer_pos M
  have hr : 0 ≤ innerRadius (f t) := norm_nonneg _
  have hq : 0 ≤ |e|+outerMass M*Detection.gravity M/d := by positivity
  rw [allowance,le_div_iff₀ hp]
  have hx := mul_le_mul_of_nonneg_left hb hq
  rcases hr.eq_or_lt with hz|hz
  · rw [←hz,zero_mul,zero_mul]
    rw [←hz,mul_zero] at hx
    linarith only [hx,binding_pos M]
  have ho := Ejection.outside_regular (hd.trans_le hs) hz
  have he := (H.regular ho).1
  rw [Masses.energyOf,Flyout.kinetic_identity] at he
  have hi := binding_le M hd hs
  have hu := mul_nonneg hw.le (sq_nonneg ‖Flyout.offset M (deriv f t)‖)
  have h' : innerMass M * ‖pair (deriv f t)‖^2 ≤
      2*binding M / innerRadius (f t) + 2*(|e|+outerMass M*Detection.gravity M/d) := by
    rw [mul_div_assoc]
    linarith only [he,hi,hu,le_abs_self e]
  have h := mul_le_mul_of_nonneg_right h' hr
  rw [add_mul,div_mul_cancel₀ _ hz.ne'] at h
  linarith only [h,hx]

/-- At a binary the value is zero independently of Lean's totalized derivative. -/
def turn (f : ℝ → Triple3) (t : ℝ) := spin (f t) (deriv f t)

lemma turn_small (H : Physical M e f t) (hd : 0 < d)
    (hs : d ≤ separation (f t)) (hb : innerRadius (f t) ≤ B) :
    ‖turn f t‖^2 ≤ innerRadius (f t) * allowance M e B d := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (moment_le _ _) 2).trans
  rw [mul_pow,sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (amount H hd hs hb) (norm_nonneg _)

lemma turn_zero (h : innerRadius (f t) = 0) : turn f t = 0 := by
  have hz := norm_eq_zero.mp h
  simp only [turn,spin,hz]
  ext i
  fin_cases i <;> simp [moment]

lemma turn_cont (H : Flight M e D f) (ht : t ∈ D) (hs : 0 < separation (f t)) :
    ContinuousAt (turn f) t := by
  have hi := H.laws _ ht
  rcases (show 0 ≤ innerRadius (f t) from norm_nonneg _).eq_or_lt with hz|hz
  · have hv : ContinuousAt (fun s => innerRadius (f s)) t :=
      (pair_cont.continuousAt.comp hi.cont).norm
    have ha := Ejection.separation_continuous.continuousAt.comp hi.cont
    let d := separation (f t)/2
    have hd : 0 < d := div_pos hs two_pos
    rw [ContinuousAt,turn_zero hz.symm]
    refine squeeze_zero_norm' (a:=fun u => √(innerRadius (f u) * allowance M e 1 d)) ?_ ?_
    · filter_upwards [H.near ht,ha.eventually (lt_mem_nhds (_root_.half_lt_self hs)),
        hv.eventually (gt_mem_nhds (hz ▸ one_pos : innerRadius (f t) < 1))] with u hu hd' hb
      exact Real.le_sqrt_of_sq_le (turn_small hu hd hd'.le hb.le)
    simpa only [Pi.mul_apply,←hz,zero_mul,Real.sqrt_zero] using
      (hv.mul (continuousAt_const (y:=allowance M e 1 d))).sqrt.tendsto
  obtain ⟨_,hf,hg⟩ := hi.regular (Ejection.outside_regular hs hz)
  exact (Bounds.spin_rate hf.hasDerivAt hg).continuousAt

end BoundedPair
end Tidal

end ThreeBody.Space
