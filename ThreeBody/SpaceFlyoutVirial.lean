module

public import ThreeBody.SpaceFlyoutOutgoing

/-! # Two scalar curvature tests on a bounded binary -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal

namespace Detection
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j : ℝ}

/-- A uniformly positive second derivative on a ray is incompatible with
a bounded function, with no assumption on its initial velocity. -/
lemma grows {p : ℝ → ℝ} (hc : 0 < c)
    (h : ∀ᶠ t in atTop, ∃ d, HasDerivAt p d t ∧ c ≤ d) : Tendsto p atTop atTop := by
  obtain ⟨u,hu⟩ := eventually_atTop.mp h
  apply Filter.tendsto_atTop.mpr
  intro z
  filter_upwards [eventually_ge_atTop u, eventually_ge_atTop ((z-p u)/c+u)] with t ht hb
  have hm := (div_le_iff₀ hc).mp (show (z-p u)/c ≤ t-u by linarith only [hb])
  have hh : p u-c*u ≤ p t-c*t := by
    refine increase (p₀:=fun s => p s-c*s) ht ?_
    intro s hs
    obtain ⟨d,hd,hc'⟩ := hu s hs.1
    exact ⟨_,hd.sub ((hasDerivAt_id' s).const_mul c),by linarith only [hc']⟩
  linarith only [hm,hh]

lemma bounded {p q : ℝ → ℝ} (hc : 0 < c)
    (h : ∀ᶠ t in atTop, p t ≤ B ∧ HasDerivAt p (q t) t ∧
      ∃ d, HasDerivAt q d t ∧ c ≤ d) : False := by
  have hq := grows (p:=q) hc (h.mono fun _ hx => hx.2.2)
  have hp := grows (p:=p) zero_lt_one ((h.and (hq.eventually (eventually_ge_atTop 1))).mono
    fun t hx => ⟨_,hx.1.2.1,hx.2⟩)
  obtain ⟨_,hu,hl⟩ := (h.and (hp.eventually (eventually_gt_atTop B))).exists
  exact hl.not_ge hu.1

def dilation (f : ℝ → Triple3) (t : ℝ) := ⟪pair (f t),pair (deriv f t)⟫
def effect (M : Masses) (f : ℝ → Triple3) (t : ℝ) :=
  ⟪pair (f t),Bounds.field M (f t)⟫

lemma squared_rate (hf : HasDerivAt f (deriv f t) t) :
    HasDerivAt (fun u => ‖pair (f u)‖^2/2) (dilation f t) t := by
  convert! (pair_deriv hf).norm_sq.div_const 2 using 1
  unfold dilation
  ring

lemma virial (hf : HasDerivAt f (deriv f t) t) (ha : HasDerivAt (deriv f) (M.accel (f t)) t)
    (hp : 0 < ‖pair (f t)‖) :
    HasDerivAt (dilation f)
      (2*specific M (f t) (deriv f t) + gm M/‖pair (f t)‖ + effect M f t) t := by
  convert! (pair_deriv hf).inner ℝ (pair_deriv ha) using 1
  rw [Bounds.relative,inner_sub_right,pull,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  unfold specific effect
  field_simp
  ring

def radial (f : ℝ → Triple3) (t : ℝ) := dilation f t / ‖pair (f t)‖
def bend (M : Masses) (f : ℝ → Triple3) (t : ℝ) :=
  (‖spin (f t) (deriv f t)‖^2/‖pair (f t)‖^2 - gm M/‖pair (f t)‖ + effect M f t) /
    ‖pair (f t)‖

lemma separation_rate (hf : HasDerivAt f (deriv f t) t) (hp : 0 < ‖pair (f t)‖) :
    HasDerivAt (fun s => ‖pair (f s)‖) (radial f t) t :=
  Burrau.radial_rate (u:=fun s => pair (f s)) hp (pair_deriv hf)

lemma bend_rate (hf : HasDerivAt f (deriv f t) t) (ha : HasDerivAt (deriv f) (M.accel (f t)) t)
    (hp : 0 < ‖pair (f t)‖) :
    HasDerivAt (radial f) (bend M f t) t := by
  convert! (virial hf ha hp).div (separation_rate hf hp) hp.ne' using 1
  unfold bend radial dilation specific spin
  rw [moment_norm]
  field_simp
  ring

end Detection

end Tidal

end ThreeBody.Space
