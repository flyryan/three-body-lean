module

public import ThreeBody.SpatialSpacingCalendar

/-! # A one-period estimate from a scaled derivative and a periodic correction -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Spacing
open Variation
variable {k l b T s t δ : ℝ}
open Burrau (moment)
open Tilt (mass axis base normal)
open RadialPhase (reaction)
variable {p q r a : ℝ} {φ : ℝ → ℝ}

variable {P : ℝ} {d : ℕ → ℝ} {J H X : ℝ → E} {C A : E}

lemma slow (ht : Tendsto d atTop atTop) (hm : StrictMono d) (hp : 0 < P)
    (hd : TimeLaw d P) (hr : ∀ᶠ t in atTop, HasDerivAt X (H t) t)
    (hh : Tendsto H atTop (𝓝 0)) :
    Tendsto (fun n => X (d (n+1))-X (d n)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hs := (step hd).eventually (gt_mem_nhds (show P < 2*P by linarith))
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    (hr.and (Metric.tendsto_nhds.mp hh (ε/(3*P)) (by positivity)))
  filter_upwards [ht.eventually (eventually_ge_atTop T),hs] with n hn h
  have hl := (hm (Nat.lt_succ_self n)).le
  have hz := norm_image_sub_le_of_norm_deriv_le_segment' (f:=X) (f':=H)
    (a:=d n) (b:=d (n+1)) (C:=ε/(3*P))
    (fun t ht => (hT t (hn.trans ht.1)).1.hasDerivWithinAt)
    (fun t ht => (by simpa using (hT t (hn.trans ht.1)).2.le))
    (d (n+1)) (right_mem_Icc.mpr hl)
  rw [dist_zero_right]
  apply hz.trans_lt
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left (by linarith only [hp,h]) he

def balance (J X : ℝ → E) (C A : E) (t : ℝ) :=
  t^3 • J t - X t - t • ((3:ℝ) • C + A)

lemma balance_rate (hj : DifferentiableAt ℝ J t) (hx : HasDerivAt X (H t-A) t)
    (C : E) :
    HasDerivAt (balance J X C A) ((3:ℝ) • (t^2 • J t-C) + (t^3 • deriv J t-H t)) t := by
  convert! ((((hasDerivAt_id' t).pow 3).smul hj.hasDerivAt).sub hx).sub
    ((hasDerivAt_id' t).smul_const ((3:ℝ) • C + A)) using 1
  norm_num [smul_smul,smul_sub]
  abel

theorem sum_cubes (ht : Tendsto d atTop atTop) (hm : StrictMono d) (hp : 0 < P)
    (hd : TimeLaw d P) (hj : Tendsto (fun t => t^2 • J t) atTop (𝓝 C))
    (hr : ∀ᶠ t in atTop, DifferentiableAt ℝ J t)
    (he : Tendsto (fun t => t^3 • deriv J t-H t) atTop (𝓝 0))
    (hx : ∀ t, HasDerivAt X (H t-A) t) (hX : Function.Periodic X P) :
    Tendsto (fun n => (d (n+1))^3 • J (d (n+1)) - (d n)^3 • J (d n))
      atTop (𝓝 (P • ((3:ℝ) • C + A))) := by
  have hh := ((hj.sub_const C).const_smul (3:ℝ)).add he
  rw [sub_self,smul_zero,add_zero] at hh
  have hb := slow ht hm hp hd (hr.mono fun t h => balance_rate h (hx t) C) hh
  obtain ⟨x,h⟩ := samples hd (continuous_iff_continuousAt.mpr fun t =>
    (hx t).continuousAt) hX
  have hw := (hb.add ((h.comp (tendsto_add_atTop_nat 1)).sub h)).add
    ((step hd).smul_const ((3:ℝ) • C + A))
  rw [sub_self,zero_add,zero_add] at hw
  refine hw.congr fun n => ?_
  simp only [balance,Function.comp_apply,sub_smul]
  abel

end Tidal.Shooting.Slow.Spacing

end ThreeBody.Space
