module

public import ThreeBody.ReadSnapshot

/-! # Changing length, time and energy units in a Newtonian fall -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {h d a b c k g : ℝ}

namespace Slice
open Metric Topology
variable {I J e : ℝ} {X Y : Domain E M h} {s z : Triple}

/-- The time multiplier for the length multiplier a. -/
def factor (a : ℝ) := a * √a

lemma factor_pos (ha : 0 < a) : 0 < factor a := mul_pos ha (sqrt_pos_of_pos ha)

lemma factor_cont : Continuous factor := continuous_id.mul continuous_id.sqrt

def unscale (a : ℝ) (q : ℝ → Bodies E) (t : ℝ) := a⁻¹ • q (factor a * t)
def unscaleV (a : ℝ) (v : ℝ → Bodies E) (t : ℝ) := √a • v (factor a * t)

lemma scale_pull (y : E) (ha : 0 < a) : pull (a⁻¹ • y) = a^2 • pull y := by
  simp only [pull,norm_smul,Real.norm_of_nonneg (inv_pos.mpr ha).le,mul_pow,inv_pow,
    mul_inv,inv_inv,smul_smul]
  congr 1
  field_simp

lemma scale_accel (M : Masses) (Q : Bodies E) (ha : 0 < a) :
    M.accel (a⁻¹ • Q) = a^2 • M.accel Q := by
  simp only [Masses.accel,Prod.smul_fst,Prod.smul_snd,← smul_sub,scale_pull _ ha,
    Prod.smul_mk,Prod.mk.injEq]
  constructor
  · module
  constructor <;> module

lemma scale_rank (ha : 0 < a) (hq : triangle Q) : triangle (a⁻¹ • Q) := by
  rw [← real_iff,lengths_scale _ (inv_pos.mpr ha),area_scale]
  exact mul_pos (pow_pos (inv_pos.mpr ha) _) ((real_iff Q).mpr hq)

lemma scale_binding (M : Masses) (Q : Bodies E) (ha : 0 < a) :
    M.binding (a⁻¹ • Q) = a * M.binding Q := by
  change Hill.potential M (distances (a⁻¹ • Q)) = a * Hill.potential M (distances Q)
  rw [lengths_scale _ (inv_pos.mpr ha),Hill.scaled_potential,div_inv_eq_mul,mul_comm]

lemma scale_speed (ha : 0 < a) (hd : HasDerivAt q (v (factor a * t)) (factor a * t)) :
    HasDerivAt (unscale a q) (unscaleV a v t) t := by
  have hg := (scale_deriv hd).const_smul a⁻¹
  rwa [smul_smul,show a⁻¹ * factor a = √a by rw [factor,inv_mul_cancel_left₀ ha.ne']] at hg

lemma scale_force (ha : 0 < a)
    (hd : HasDerivAt v (M.accel (q (factor a * t))) (factor a * t)) :
    HasDerivAt (unscaleV a v) (M.accel (unscale a q t)) t := by
  have hg := (scale_deriv hd).const_smul (√a)
  rw [unscale,scale_accel M _ ha]
  rwa [smul_smul,show √a * factor a = a^2 by
    rw [factor,mul_left_comm,Real.mul_self_sqrt ha.le,sq]] at hg

end Slice

end ThreeBody.Release
