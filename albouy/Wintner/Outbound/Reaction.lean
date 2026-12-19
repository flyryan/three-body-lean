module

public import Outbound.Small

@[expose] public section
noncomputable section
namespace Outbound
open Set Filter Topology Polynomial

open Metric MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u b c : E} {F : E → E} {h k : ℝ → E} {a d s t : ℝ}
open scoped NNReal
variable {U : Set E} {K : ℝ≥0}

def react (F : E → E) (u b : E) (h : ℝ → E) (s : ℝ) :=
  (2/s) • (F (scaled u b (F u) h s)-F u)

namespace Small
variable (w : Small u b (F u) U K a) (l : LipschitzOnWith K F U)
include w l

lemma bound (f : UnitPath h) (t₀ : t∈Icc 0 a) :
    ‖react F u b h t‖ ≤ 2*(K:ℝ)*control b (F u) t := by
  rcases t₀.1.eq_or_lt with e|e
  · subst t; simp [react]
  rw [react,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0<(2:ℝ)/t),←dist_eq_norm]
  apply le_trans (mul_le_mul_of_nonneg_left
    ((l.dist_le_mul _ (w.near h f t₀) _ w.start).trans
      (mul_le_mul_of_nonneg_left (scaled_bound u b (F u) f e.le) K.coe_nonneg)) (by positivity))
  exact le_of_eq (by field_simp)

lemma continuous (f : UnitPath h) : ContinuousOn (react F u b h) (Icc 0 a) := by
  intro s p
  by_cases z : s=0
  · subst s
    have d : Tendsto (fun t=> 2*(K:ℝ)*control b (F u) t) (𝓝[Icc 0 a] 0) (𝓝 0) := by
      simpa only [ContinuousWithinAt,Pi.mul_def,control_zero,mul_zero] using
        (continuous_const.mul (control_cont b (F u)) :
          Continuous (fun t=>2*(K:ℝ)*control b (F u) t)).continuousWithinAt
          (x:=0) (s:=Icc 0 a)
    rw [ContinuousWithinAt,show react F u b h 0=0 by simp [react],
      tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds d
      (.of_forall fun _ => norm_nonneg _) (eventually_mem_nhdsWithin.mono fun _ e => w.bound l f e)
  have g := (l.continuousOn.comp (scaled_cont _ _ _ f.1 w.pos.le) (w.near h f)) s p
  exact (continuousWithinAt_const.div continuousWithinAt_id z).smul
    (g.sub continuousWithinAt_const)

lemma lip (f : UnitPath h) (g : UnitPath k) (p : 0≤d) (v : ∀ t, dist (h t) (k t)≤d)
    (ts : t∈Icc 0 a) :
    dist (react F u b h t) (react F u b k t) ≤ 1/2*d := by
  rcases ts.1.eq_or_lt with e|e
  · subst t; simp only [react,div_zero,zero_smul,dist_self];positivity
  rw [react,react,dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0<(2:ℝ)/t),←dist_eq_norm,dist_sub_right]
  apply le_trans (mul_le_mul_of_nonneg_left
    ((l.dist_le_mul _ (w.near h f ts) _ (w.near k g ts)).trans
      (mul_le_mul_of_nonneg_left (scaled_gap u b (F u) f.1 g.1 v e.le) K.coe_nonneg))
        (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_right (w.shrink t ts) p)
  exact le_of_eq (by field_simp;ring)
end Small

end Outbound
