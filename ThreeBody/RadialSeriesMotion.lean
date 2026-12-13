module

public import ThreeBody.RadialSeriesComparison

/-! # The inward rate on a total approach in any inner product space -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Sundman.RadialSeries

variable {e k r d t x y z a b f v u T s : ℝ} {n m : ℕ} {I R U B : ℝ → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Masses} {Q V : Bodies E} {q v₀ : ℝ → Bodies E} {W : ℝ → ℝ}

/-- The squared norm of the velocity left after removing a common
dilation, with translation already removed by the mass norm. -/
lemma residual_law (M : Masses) (Q V : Bodies E) (a : ℝ) :
    M.spread (V-a • Q) = M.spread V - 2*a*M.relative Q V + a^2*M.spread Q := by
  have he (u v x y : E) : u - a • x - (v - a • y) = u-v - a • (x-y) := by module
  have h (v x : E) :
      ⟪v - a • x,v - a • x⟫ = ⟪v,v⟫ - 2*a*⟪x,v⟫ + a^2*⟪x,x⟫ := by
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm v x]
    ring
  simp only [Masses.spread,Masses.relative,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,
    Prod.smul_snd,he,h]
  ring

theorem radial_sq (h : 0 < M.spread Q) (V : Bodies E) :
    M.relative Q V ^ 2 ≤ M.spread Q * M.spread V := by
  obtain ⟨F,hf⟩ := M.exists_euler
  have hv : 0 ≤ M.spread (V-(M.relative Q V/M.spread Q) • Q) := by
    rw [M.spread_eq hf]
    positivity
  rw [residual_law] at hv
  field_simp at hv
  linarith only [hv]

theorem rate_identity (H : Total M T q v₀)
    (A : Approach T e (fun t => ordinary (q t))
      (fun t => M.spread (q t)) W (fun t => M.spread (v₀ t)))
    (ht : t ∈ Ioo 0 T) (hg : ordinary (q t)) :
    W t+e*t = M.relative (q t) (v₀ t) := by
  have hu := (A.size_deriv _ ht hg).unique (M.spread_deriv (H.speed t ht hg))
  rw [Masses.inward] at hu
  linarith only [hu]

theorem kinetic (H : Total M T q v₀)
    (A : Approach T e (fun t => ordinary (q t))
      (fun t => M.spread (q t)) W (fun t => M.spread (v₀ t))) :
    ∀ t ∈ Ioo 0 T, ordinary (q t) →
      (W t+e*t)^2 ≤ M.spread (q t) * M.spread (v₀ t) := by
  intro t ht hg
  rw [rate_identity H A ht hg]
  exact radial_sq (H.earlier _ (Ioo_subset_Ico_self ht)) _

end ThreeBody.Sundman.RadialSeries
