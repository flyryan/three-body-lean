module

public import Tide.Signal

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

local notation "cz" => PowerSeries ℂ
local notation "zc" => (PowerSeries.C (R:=ℂ))
local notation "zx" => (PowerSeries.X (R:=ℂ))
local notation "atₓ" => (PowerSeries.coeff (R:=ℂ))
variable {b A B : ℂ} {p q : ℤ} {c : ℝ} {z f g : ps} {R : Graph}
variable {F H U : bk} {F' H' : cz} {n : ℕ}
open Complex

lemma side {y : ℂ} (h : 0 ≤ y.re) : ‖y-1‖ ≤ ‖y^2-1‖ := by
  have v := (le_abs_self _).trans (abs_re_le_norm (y+1))
  rw [add_re,one_re] at v
  rw [show y^2-1=(y-1)*(y+1) by ring,norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) (by linarith)

lemma sign_fixed {u : ℝ → ℂ} (k : ∀ᶠ t in 𝓝[>] (0:ℝ), ContinuousAt u t)
    (a : Tendsto (fun t=>(u t)^2) (𝓝[>] 0) (𝓝 1)) :
    ∃ e : ℂ, e^2=1 ∧ Tendsto u (𝓝[>] 0) (𝓝 e) := by
  have v := continuous_re.continuousAt.tendsto.comp a
  rw [one_re] at v
  obtain ⟨b,h,o⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (k.and (v.eventually (lt_mem_nhds (show (0:ℝ)<1 by norm_num))))
  have c : ContinuousOn (fun t=>(u t).re) (Ioo 0 b) :=
    continuous_re.comp_continuousOn (fun _ j=>(o j).1.continuousWithinAt)
  have nz (t) (j : t∈Ioo 0 b) : (u t).re≠0 := by
    intro z
    have y := (o j).2
    change 0<((u t)^2).re at y
    rw [sq,mul_re,z] at y
    nlinarith [sq_nonneg (u t).im]
  by_cases y : ∀ t ∈ Ioo 0 b, 0 ≤ (u t).re
  · refine ⟨1,one_pow _,Metric.tendsto_nhds.mpr ?_⟩
    intro e d
    filter_upwards [Ioo_mem_nhdsGT h, Metric.tendsto_nhds.mp a e d] with t j i
    rw [dist_eq_norm] at i ⊢
    exact (side (y t j)).trans_lt i
  push Not at y
  obtain ⟨x,j,q⟩ := y
  refine ⟨-1,by norm_num,Metric.tendsto_nhds.mpr ?_⟩
  intro e d
  filter_upwards [Ioo_mem_nhdsGT h, Metric.tendsto_nhds.mp a e d] with t l i
  have m : 0≤(-u t).re := by
    rw [neg_re,le_neg]
    by_contra! v
    obtain ⟨s,j,w⟩ := isPreconnected_Ioo.intermediate_value j l c
      (show (0:ℝ) ∈ Icc (u x).re (u t).re from ⟨q.le,by linarith⟩)
    exact nz _ j w
  rw [dist_eq_norm] at i ⊢
  have z := side m
  rw [neg_sq,show -u t-1= -(u t- -1) by ring,norm_neg] at z
  exact z.trans_lt i

lemma square_limit {u : ℝ → ℂ} (k : ∀ᶠ t in 𝓝[>] (0:ℝ), ContinuousAt u t)
    (a : Tendsto (fun t=>(u t)^2) (𝓝[>] 0) (𝓝 A)) (i : A≠0) :
    ∃ v, v^2=A ∧ Tendsto u (𝓝[>] 0) (𝓝 v) := by
  have e : Reef.root A ≠ 0 := by
    intro j
    apply i
    rw [←root_ok A,j];norm_num
  obtain ⟨s,l,m⟩ := sign_fixed (u:=fun t=>u t/Reef.root A)
    (k.mono (fun _ w=>w.div_const _))
    (by simpa [div_pow,root_ok,i] using a.div_const A)
  refine ⟨s*Reef.root A,by rw [mul_pow,l,root_ok,one_mul],?_⟩
  simpa [e] using m.mul_const (Reef.root A)

end Tide
