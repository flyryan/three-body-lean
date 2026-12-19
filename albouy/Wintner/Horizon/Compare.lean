module

public import Horizon.Separate
public import Horizon.Reverse

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Tilt Four
open scoped Matrix
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {I : Set ℝ}
  {q v : ℝ → Row ι ℝ} {u : Row ι ℝ}

variable {r w : ℝ → Row ι ℝ} {K : ℝ}

lemma coordinates_norm (x : Row ι ℝ) (i : ι) (j : Idx) : |x i j|≤‖x‖ := by
  rw [←Real.norm_eq_abs]
  exact (norm_le_pi_norm (x i) j).trans (norm_le_pi_norm x i)

lemma force_difference (s : Separate m I q v u) (t : Separate m I r w u) :
    ∃ K : ℝ, 0≤K ∧ ∀ᶠ y : ℝ in atTop, ∀ i j,
      |force m (q y) i j-force m (r y) i j|≤K*‖q y-r y‖/y^3 := by
  obtain ⟨L,U,b,a⟩ := (smooth_force (n:=1) m s.away).exists_lipschitzOnWith
  refine ⟨L,L.coe_nonneg,?_⟩
  filter_upwards [s.limit.eventually b,t.limit.eventually b,eventually_gt_atTop 0]
    with y e f h i j
  have z := a.dist_le_mul (atScale q y) e (atScale r y) f
  rw [dist_eq_norm,dist_eq_norm,show atScale q y-atScale r y=y⁻¹ • (q y-r y) from
    (smul_sub y⁻¹ (q y) (r y)).symm,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h)] at z
  have c : |force m (atScale q y) i j-force m (atScale r y) i j| ≤ L*(y⁻¹*‖q y-r y‖) :=
    (coordinates_norm _ i j).trans z
  rw [←force_scale q m i j h,←force_scale r m i j h,←sub_div,←sub_div,
    abs_div,abs_div,abs_of_pos h]
  apply le_trans (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right c h.le) h.le)
  exact le_of_eq (by field_simp)

def Gives (m : ι → ℝ) (q : ℝ → Row ι ℝ) (u b : Row ι ℝ) :=
  ∀ i j, Tendsto (fun t => q t i j - t*u i j + force m u i j*Real.log t) atTop (𝓝 (b i j))

lemma difference_limit {b : Row ι ℝ} (s : Gives m q u b) (t : Gives m r u b) :
    Tendsto (fun y => q y - r y) atTop (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  simpa using (s i j).sub (t i j)

lemma velocity_limit (s : Separate m I q v u) (t : Separate m I r w u) :
    Tendsto (fun y => v y - w y) atTop (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  simpa using (s.slope_at i j).limit.1.sub (t.slope_at i j).limit.1

end Horizon
