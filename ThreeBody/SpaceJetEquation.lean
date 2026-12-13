module

public import ThreeBody.SpaceJetSum

/-! # Coefficient balance for the transformed clock factor one minus z squared -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open Polynomial Metric

lemma discCoeff_deriv (f : ℂ → ℂ) (m : ℕ) :
    discCoeff (deriv f) m = ((m:ℂ)+1) * discCoeff f (m+1) := by
  rw [discCoeff,discCoeff,iteratedDeriv_succ',Nat.factorial_succ]
  simp only [smul_eq_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have hn : ((m:ℂ)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  field_simp

lemma discCoeff_lag {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0) (m : ℕ) :
    discCoeff (fun z => deriv f z * z^2) m = ((m-1:ℕ):ℂ) * discCoeff f (m-1) := by
  have hh := Fits.prefix (n := m) (a := discCoeff (deriv f)) h.deriv (fun _ _ => rfl)
  rw [(hh.mul (Fits.power m 2)).matchCoeff m le_rfl,coeff_mul_X_pow']
  rcases m with _|_|m
  · simp
  · simp
  · rw [ite_eq_left (by omega),prefixPoly_coeff _ (by omega),discCoeff_deriv]
    simp

lemma discCoeff_factor {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0) (m : ℕ) :
    discCoeff (fun z => deriv f z - deriv f z * z^2) m =
      ((m:ℂ)+1) * discCoeff f (m+1) - ((m-1:ℕ):ℂ) * discCoeff f (m-1) := by
  rw [← discCoeff_deriv,← discCoeff_lag h]
  have hp : AnalyticAt ℂ (fun z : ℂ => deriv f z * z^2) 0 :=
    h.deriv.fun_mul (analyticAt_id.fun_pow 2)
  simp only [discCoeff,iteratedDeriv_fun_sub (n := m)
    h.deriv.contDiffAt hp.contDiffAt,smul_sub]

lemma discCoeff_balance {f g : ℂ → ℂ} {δ : ℂ}
    (hf : AnalyticAt ℂ f 0) (hd : ∀ z : ℂ, ‖z‖ < 1 →
      HasDerivAt f (δ / (1-z^2) * g z) z) (m : ℕ) :
    ((m:ℂ)+1) * discCoeff f (m+1) =
      ((m-1:ℕ):ℂ) * discCoeff f (m-1) + δ * discCoeff g m := by
  have he : (fun z => deriv f z - deriv f z * z^2) =ᶠ[𝓝 (0:ℂ)] fun z => δ * g z := by
    filter_upwards [ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1)] with z hz
    have hz' : ‖z‖ < 1 := by simpa [mem_ball] using hz
    have hn : 1-z^2 ≠ 0 := by
      intro hh
      have hl : ‖z^2‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) hz' (by decide)
      rw [← sub_eq_zero.mp hh,norm_one] at hl
      exact lt_irrefl _ hl
    rw [(hd _ hz').deriv]
    field_simp
  rw [← sub_eq_iff_eq_add',← discCoeff_factor hf]
  rw [discCoeff,discCoeff,he.iteratedDeriv_eq m,iteratedDeriv_const_mul_field]
  simp only [smul_eq_mul]
  ring

end ThreeBody.Space
