module

public import ThreeBody.SpatialAverageSharp

/-! # Recovering an inverse-power coefficient by integration at infinity -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
lemma tail_zero (hn : 0 < n)
    (h₀ : Tendsto X atTop (𝓝 0)) (hd : ∀ᶠ t in atTop, HasDerivAt X (Y t) t)
    (hy : Tendsto (fun t => t^(n+1) • Y t) atTop (𝓝 0)) :
    Tendsto (fun t => t^n • X t) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := _root_.half_pos hε
  obtain ⟨s,hs⟩ := eventually_atTop.mp ((eventually_gt_atTop (0:ℝ)).and
    (hd.and (Metric.tendsto_nhds.mp hy _ he)))
  have hp : ∀ t ≥ s, 0 < t := fun t ht => (hs t ht).1
  have hh (t : ℝ) (ht : s ≤ t) : ∃ w, HasDerivAt X w t ∧ ‖w‖ ≤ (ε/2)/t^(n+1) := by
    obtain ⟨hx,hv,hb⟩ := hs t ht
    rw [dist_zero_right,norm_smul_of_nonneg (pow_pos hx _).le,mul_comm] at hb
    exact ⟨_,hv,(le_div_iff₀ (by positivity)).mpr hb.le⟩
  obtain ⟨Z,hZ,hb⟩ := BoundedPair.power_tail (p:=fun t => t) (q:=fun _ => 1)
    hn he one_pos hp tendsto_id (fun _ _ => le_rfl) (fun t _ => hasDerivAt_id' t) hh
  have hz := tendsto_nhds_unique hZ h₀
  subst Z
  filter_upwards [eventually_ge_atTop s] with t ht
  have ht' := hp t ht
  have ha : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hc := hb t ht
  rw [zero_sub,norm_neg,mul_one] at hc
  rw [dist_zero_right,norm_smul_of_nonneg (pow_pos ht' _).le,mul_comm]
  have hv := (le_div_iff₀ (by positivity)).mp hc
  have hu := mul_le_mul_of_nonneg_left ha (show 0 ≤ ‖X t‖*t^n by positivity)
  linarith only [hu,hv,hε]

lemma inv_power (ht : 0 < t) (n : ℕ) :
    HasDerivAt (fun s : ℝ => (s^n)⁻¹) (-(n:ℝ)/t^(n+1)) t := by
  have he := ((hasDerivAt_id' t).pow n).inv (pow_ne_zero n ht.ne')
  convert! he using 1
  simp only [Pi.pow_apply]
  cases n with
  | zero => norm_num
  | succ m =>
    simp only [Nat.succ_sub_one,pow_succ]
    field_simp

theorem tail (hn : 0 < n)
    (h₀ : Tendsto X atTop (𝓝 W)) (hd : ∀ᶠ t in atTop, HasDerivAt X (Y t) t)
    (hy : Tendsto (fun t => t^(n+1) • Y t) atTop (𝓝 C)) :
    Tendsto (fun t => t^n • (X t-W)) atTop (𝓝 ((-(n:ℝ)⁻¹) • C)) := by
  let A := (-(n:ℝ)⁻¹) • C
  let Z := fun t : ℝ => X t-W-(t^n)⁻¹ • A
  let D := fun t : ℝ => Y t-(-(n:ℝ)/t^(n+1)) • A
  have hz : Tendsto Z atTop (𝓝 0) := by
    have hl := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp (tendsto_pow_atTop hn.ne')
    simpa only [Z,Function.comp_def,sub_self,zero_smul] using
      (h₀.sub_const W).sub (hl.smul_const A)
  have dv : ∀ᶠ t in atTop, HasDerivAt Z (D t) t := by
    filter_upwards [hd,eventually_gt_atTop (0:ℝ)] with t h ht
    exact (h.sub_const W).sub ((inv_power ht n).smul_const A)
  have dy : Tendsto (fun t => t^(n+1) • D t) atTop (𝓝 0) := by
    apply (show Tendsto (fun t => t^(n+1) • Y t-C) atTop (𝓝 0) by
      simpa only [sub_self] using hy.sub_const C).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    dsimp only [D]
    rw [smul_sub,smul_smul]
    dsimp only [A]
    rw [smul_smul,show (t^(n+1)*(-(n:ℝ)/t^(n+1)))*(-(n:ℝ)⁻¹) = 1 by
      field_simp,one_smul]
  have h := (tail_zero hn hz dv dy).add_const A
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  dsimp only [Z]
  rw [smul_sub,smul_inv_smul₀ (by positivity),sub_add_cancel]

end Tidal.LongRange

end ThreeBody.Space
