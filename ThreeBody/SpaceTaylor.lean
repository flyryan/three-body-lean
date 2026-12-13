module

public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Complex.Liouville

/-! # Taylor coefficients on the open disk and a geometric tail estimate -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open Metric
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Normalized coefficients at zero. -/
def discCoeff (f : ℂ → F) (m : ℕ) : F :=
  (m.factorial : ℂ)⁻¹ • iteratedDeriv m f 0

lemma discCoeff_zero (f : ℂ → F) : discCoeff f 0 = f 0 := by
  simp [discCoeff]

lemma discCoeff_tail {a : ℕ → F} {C : ℝ} (ha : ∀ m, ‖a m‖ ≤ C)
    {z : ℂ} (hz : ‖z‖ < 1) {w : F} (hs : HasSum (fun m => z^m • a m) w)
    (N : ℕ) :
    ‖w - ∑ m ∈ Finset.range N, z^m • a m‖ ≤ C * ‖z‖^N / (1 - ‖z‖) := by
  rw [← dist_eq_norm,dist_comm]
  refine dist_le_of_le_geometric_of_tendsto ‖z‖ C hz ?_ hs.tendsto_sum_nat N
  intro m
  rw [Finset.sum_range_succ,dist_self_add_right,norm_smul,norm_pow,mul_comm C]
  exact mul_le_mul_of_nonneg_left (ha m) (by positivity)

variable [CompleteSpace F] {f : ℂ → F} {C : ℝ}

lemma discCoeff_bound (hf : DifferentiableOn ℂ f (ball 0 1))
    (hb : ∀ z, ‖z‖ < 1 → ‖f z‖ ≤ C) (m : ℕ) : ‖discCoeff f m‖ ≤ C := by
  have hr : Tendsto (fun r : ℝ => ‖iteratedDeriv m f 0‖ * r^m) (𝓝[<] 1)
      (𝓝 ‖iteratedDeriv m f 0‖) := by
    simpa using (((show Tendsto (fun r : ℝ => r) (𝓝[<] 1) (𝓝 1) from
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).pow m).const_mul
        ‖iteratedDeriv m f 0‖)
  rw [discCoeff,norm_smul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀
    (by exact_mod_cast Nat.factorial_pos m : 0 < (m.factorial:ℝ))]
  apply le_of_tendsto hr
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with r hr'
  have hd : DiffContOnCl ℂ f (ball 0 r) :=
    (hf.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hr'.2))).diffContOnCl
  apply (le_div_iff₀ (pow_pos hr'.1 m)).mp
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hr'.1 hd
  intro z hz
  exact hb z ((show ‖z‖ = r by simpa [mem_sphere] using hz).trans_lt hr'.2)

lemma discCoeff_sum (hf : DifferentiableOn ℂ f (ball 0 1))
    {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun m => z^m • discCoeff f m) (f z) := by
  have h := Complex.hasSum_taylorSeries_on_ball hf (z := z) (by simpa [mem_ball] using hz)
  simpa only [discCoeff,sub_zero,smul_smul,mul_comm (_ : ℂ)⁻¹] using h

theorem discCoeff_certificate (hf : DifferentiableOn ℂ f (ball 0 1))
    (hb : ∀ z, ‖z‖ < 1 → ‖f z‖ ≤ C) :
    (∀ m, ‖discCoeff f m‖ ≤ C) ∧ ∀ z : ℂ, ‖z‖ < 1 →
      HasSum (fun m => z^m • discCoeff f m) (f z) ∧
        ∀ N : ℕ, ‖f z - ∑ m ∈ Finset.range N, z^m • discCoeff f m‖ ≤
          C * ‖z‖^N / (1 - ‖z‖) := by
  have h := discCoeff_bound hf hb
  exact ⟨h,fun _ hz => ⟨discCoeff_sum hf hz,discCoeff_tail h hz (discCoeff_sum hf hz)⟩⟩

end ThreeBody.Space
