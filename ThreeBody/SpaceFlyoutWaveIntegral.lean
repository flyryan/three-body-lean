module

public import ThreeBody.SpaceFlyoutWaveReduction

/-! # Summable residuals on the whole forward orbit -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi radialSpeed)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {s t r e p k a b R h c d : ℝ} {z w m n v : ℂ} {x y : E}
lemma decay_limit (hp : 1 ≤ p) : Tendsto (decay p) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _
    (tendsto_id.const_mul_atTop (show 0 < 24/100*p by positivity)))

lemma decay_deriv (hp : 1 ≤ p) (hs : 0 ≤ s) :
    HasDerivAt (decay p) (-(24/100*p/500)*decay p s^2) s := by
  have hd := ((hasDerivAt_id' s).const_mul (24/100*p)).const_add 500
  convert! (hasDerivAt_const s (500:ℝ)).div hd (show 500+24/100*p*s ≠ 0 by positivity) using 1
  dsimp only [decay]
  field_simp
  ring

/-- Integrated error for a residual bounded by c times decay^(N+1). -/
def budget (N : ℕ) (p c : ℝ) := 500*c/(24/100*p*N)

lemma primitive {N : ℕ} (hN : 0 < N) (hp : 1 ≤ p) (hs : 0 ≤ s) :
    HasDerivAt (fun t => budget N p c * decay p t^N) (-(c*decay p s^(N+1))) s := by
  convert! ((decay_deriv hp hs).pow N).const_mul (budget N p c) using 1
  rw [budget,←Nat.sub_add_cancel hN,pow_succ (n:=N-1+1),pow_succ]
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  have hm : 0 < p := by linarith
  field_simp

lemma total {N : ℕ} (hN : 0 < N) (hp : 1 ≤ p) (hc : 0 ≤ c)
    {g : ℝ → ℝ} (hz : Tendsto g atTop (𝓝 0))
    (hd : ∀ s ≥ 0, ∃ d, HasDerivAt g d s ∧ |d| ≤ c*decay p s^(N+1)) :
    |g 0| ≤ budget N p c := by
  have h0 : decay p 0 = 1 := by norm_num [decay]
  have hn : 0 ≤ budget N p c := by unfold budget;positivity
  have hi : ‖0 - g 0‖ ≤ budget N p c := by
    apply le_of_tendsto (hz.sub_const (g 0)).norm
    filter_upwards [eventually_ge_atTop 0] with t ht
    have hf : ‖g t - g 0‖ ≤ budget N p c * decay p 0^N - budget N p c * decay p t^N := by
      apply displacement (m:=g) (g₀:=fun z => budget N p c * decay p z^N) ht
      intro u hu
      obtain ⟨d,hd',he⟩ := hd u hu.1
      exact ⟨_,_,hd',primitive hN hp hu.1,by rwa [neg_neg,Real.norm_eq_abs]⟩
    rw [h0,one_pow,mul_one] at hf
    exact hf.trans (sub_le_self _ (mul_nonneg hn (pow_nonneg (decay_pos hp ht).le _)))
  simpa only [zero_sub,norm_neg,Real.norm_eq_abs] using hi

end Tidal.Shooting.Wave

end ThreeBody.Space
