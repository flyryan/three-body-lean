module

public import ThreeBody.SpaceFlyoutLock

/-! # Radial speed stays positive once the gravitational work is covered. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open Burrau
namespace Flyout

variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S t s z u v a b c d r e k L j : ℝ}
lemma offset_deriv (M : Masses) (h : HasDerivAt f Z t) :
    HasDerivAt (fun s => offset M (f s)) (offset M Z) t := by
  have ha : HasDerivAt (fun s => (f s).1) Z.1 t := h.fst
  have hb : HasDerivAt (fun s => (f s).2.1) Z.2.1 t := h.snd.fst
  exact (ha.sub hb).sub ((pair_deriv h).const_smul (right M))

def rate (M : Masses) (P Z : Triple3) : ℝ :=
  (‖offset M Z‖^2 - (speed M P Z)^2)/‖offset M P‖ +
    Early.outward (offset M P) (offset M (M.accel P))

lemma rate_lower (h : Room M L P) (Z : Triple3) :
    -(factor M/‖offset M P‖^2) ≤ rate M P Z := by
  have ha := (abs_le.mp ((Early.projection _ _ h.posR).trans h.pull_le)).1
  have hb : (speed M P Z)^2 ≤ ‖offset M Z‖^2 := by
    simpa only [speed,sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (Early.projection _ (offset M Z) h.posR) 2
  exact ha.trans (le_add_of_nonneg_left (div_nonneg (sub_nonneg.mpr hb) (norm_nonneg _)))

lemma radius_deriv (h : Room M L (f t)) (hv : HasDerivAt f (deriv f t) t) :
    HasDerivAt (fun s => ‖offset M (f s)‖) (speed M (f t) (deriv f t)) t :=
  Newton.Transport.length_deriv (offset_deriv M hv) h.posR

lemma speed_deriv (h : Room M L (f t)) (hv : HasDerivAt f (deriv f t) t)
    (ha : HasDerivAt (deriv f) (M.accel (f t)) t) :
    HasDerivAt (fun s => speed M (f s) (deriv f s)) (rate M (f t) (deriv f t)) t := by
  have hp := h.posR
  have hh := ((offset_deriv M hv).inner ℝ (offset_deriv M ha)).div
    (radius_deriv h hv) hp.ne'
  convert! hh using 1
  rw [rate,real_inner_self_eq_norm_sq]
  unfold speed Early.outward
  field_simp
  ring

lemma credit_deriv (h : Room M L (f t)) (hv : HasDerivAt f (deriv f t) t)
    (ha : HasDerivAt (deriv f) (M.accel (f t)) t) :
    HasDerivAt (fun s => credit M (f s) (deriv f s))
      (2*speed M (f t) (deriv f t)*(rate M (f t) (deriv f t)+factor M/‖offset M (f t)‖^2)) t := by
  have he := (hasDerivAt_const t (2*factor M)).div (radius_deriv h hv) h.posR.ne'
  convert! ((speed_deriv h hv ha).pow 2).sub he using 1
  norm_num
  ring

lemma rate_nonneg (h : Room M L P) (hs : 0 ≤ speed M P Z) :
    0 ≤ 2*speed M P Z*(rate M P Z+factor M/‖offset M P‖^2) :=
  mul_nonneg (by positivity) (by linarith only [rate_lower h Z])

lemma fast (h : Room M L P) (hs : 0 ≤ speed M P Z) (hc : v^2 ≤ credit M P Z) :
    v < speed M P Z := by
  have hh := h.posR
  have hf := factor_pos M
  have hp : 0 < 2*factor M / ‖offset M P‖ := by positivity
  unfold credit at hc
  by_contra! hn
  linarith only [hc,hp,pow_le_pow_left₀ hs hn 2]

end Flyout

end ThreeBody.Space
