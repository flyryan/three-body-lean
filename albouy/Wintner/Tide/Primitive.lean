module

public import Tide.Fence

@[expose] public section
noncomputable section
namespace Tide
open Set Filter Topology Polynomial
open Foam Horizon Reef
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
local notation "bk" => PowerSeries (PowerSeries ℝ)
local notation "bc" => (PowerSeries.C (R:=ps))
local notation "bx" => (PowerSeries.X (R:=ps))
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
local notation "atₑ" => (PowerSeries.coeff (R:=ps))

variable {f g : ℝ → ℂ} {p : ℤ} {A : ℂ}
def Ray (p : ℤ) (f : ℝ→ℂ) (x : ℝ) := (x:ℂ)^p * f x
def Leading (p : ℤ) (f : ℝ→ℂ) (A : ℂ) :=
  Tendsto (Ray p f) (𝓝[>] 0) (𝓝 A)
lemma showRay (f : ℝ → ℂ) (p : ℤ) {x : ℝ} (hx : 0<x) :
    ‖Ray p f x‖=x^p*‖f x‖ := by
  rw [Ray,norm_mul,norm_zpow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx]

lemma vanishing (p : ℤ) (hp : 0<p) : Tendsto (fun x:ℝ=>x^p) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le hp.le
  have v := (show Tendsto (fun x : ℝ=>x) (𝓝[>] 0) (𝓝 0) from
    tendsto_id.mono_left nhdsWithin_le_nhds).pow k
  simpa [zero_pow (show k ≠ 0 by omega)] using v

lemma small (h : ∀ᶠ x in 𝓝[>] (0:ℝ), HasDerivAt f (g x) x)
    (hp : 0<p) (d : Leading (p+1) g 0) : Leading p f 0 := by
  rw [Leading,Metric.tendsto_nhds]
  intro e he
  have he' : 0<e/2 := by positivity
  obtain ⟨r,hr,o⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (h.and (Metric.tendsto_nhds.mp d (e/2) he'))
  obtain ⟨b,a,c⟩ := exists_between hr
  have k : Tendsto (fun x : ℝ=>x^p * ‖f b‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using (vanishing p hp).mul_const ‖f b‖
  filter_upwards [Ioo_mem_nhdsGT a,k.eventually (gt_mem_nhds he')] with x w i
  have u : Icc x b ⊆ Ioo 0 r := fun _ j=>⟨w.1.trans_le j.1,j.2.trans_lt c⟩
  have g' := major (f:=f) (g:=g) w.2.le w.1 hp he' (fun _ j=>(o (u j)).1)
    (fun t j=>by
      have y := (o (u j)).2
      change dist (Ray (p+1) g t) 0<e/2 at y
      rw [dist_zero_right,showRay g _ (u j).1] at y
      exact y.le)
  rw [dist_zero_right,showRay _ _ w.1]
  have l := mul_le_mul_of_nonneg_left
    (show ‖f x‖≤ ‖f b-f x‖ + ‖f b‖ by
      simpa only [sub_sub_cancel,add_comm] using norm_sub_le (f b) (f b-f x))
    (zpow_pos w.1 p).le
  change x^p * ‖f b‖ < e/2 at i
  linarith

end Tide
