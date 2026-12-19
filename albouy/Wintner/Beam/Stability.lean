module

public import Beam.Aim

@[expose] public section
noncomputable section
namespace Beam
open Set Filter Topology Polynomial

open Four Tilt Horizon
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
variable {L : Grid ι} {Y : ι → ℝ} {W : Row ι ℝ}

lemma lipschitz (base : L.res u=0)
    (inv : ∀ W : Row ι ℝ,L.res W=0 → L.res (force m W)=0) (s : Separate m I q v u) :
    ∃ D : ℝ,0≤D ∧ ∀ᶠ t in atTop, ‖L.res (force m (q t))‖≤D*‖L.res (q t)‖/t^3 := by
  obtain ⟨K,U,b,a⟩ := (smooth_force (n:=1) m s.away).exists_lipschitzOnWith
  refine ⟨‖L.res‖*K,mul_nonneg (norm_nonneg _) K.coe_nonneg,?_⟩
  have c := (L.project.continuous.tendsto u).comp s.limit
  rw [show L.project u=u by exact (sub_eq_zero.mp base).symm] at c
  filter_upwards [s.limit.eventually b,c.eventually b,eventually_gt_atTop 0] with t p e h
  have f := a.dist_le_mul _ p _ e
  rw [dist_eq_norm,dist_eq_norm] at f
  have k := L.res.le_of_opNorm_le (le_refl _) (force m (atScale q t)-force m (L.project (atScale q t)))
  have r := k.trans (mul_le_mul_of_nonneg_left f (norm_nonneg _))
  rw [map_sub,inv _ (L.closed (atScale q t)),sub_zero] at r
  have g : force m (atScale q t)=t^2 • force m (q t) := by
    funext i j
    rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,←force_scale q m i j h]
    field_simp
  change ‖L.res (force m (atScale q t))‖ ≤ ‖L.res‖ * (K * ‖L.res (atScale q t)‖) at r
  rw [g,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (sq_pos_of_pos h),
    atScale,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h)] at r
  rw [←le_div_iff₀' (sq_pos_of_pos h)] at r
  exact r.trans_eq (by field_simp)

end Beam
