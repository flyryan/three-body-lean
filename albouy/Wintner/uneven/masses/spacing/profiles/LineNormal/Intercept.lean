module

public import LineNormal.Motion

@[expose] public section
noncomputable section
namespace LineNormal
open scoped Matrix Classical
open Four Tilt Horizon Strait Set Filter Topology Beam
open LineGuard EqualStep
variable {m : Label → ℝ} {I : Set ℝ} {Q V₀ : ℝ → Row Label ℝ} {U B : Row Label ℝ}
  {x y z : V ℝ} {α β γ u v ν σ p δ t : ℝ}


lemma scaled (l : Gives m Q U B) : Tendsto (atScale Q) atTop (𝓝 U) := by
  have p : Tendsto (fun t:ℝ=>Real.log t/t) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  refine tendsto_pi_nhds.mpr fun i=>tendsto_pi_nhds.mpr fun j=>?_
  have q:=((l i j).mul tendsto_inv_atTop_zero).sub (p.const_mul (Four.force m U i j))
  have r:=q.add_const (U i j)
  rw [mul_zero,mul_zero,sub_zero,zero_add] at r
  apply r.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [atScale,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

namespace Shift
variable (S : Shift)

/-- The intercept is measured after adding force times log of the date.
Changing the unit of time adds a constant in the force direction. -/
def intercept (m : Label → ℝ) (U B : Row Label ℝ) : Row Label ℝ :=
  fun i => S.c^2 • S.R (B i) + S.base + (S.delay * S.c⁻¹) • S.R (U i) +
    Real.log (S.c^3) • (S.c^2 • S.R (Four.force m U i))

lemma clock :
    Tendsto (fun t=>Real.log t - Real.log (S.atDate t)) atTop (𝓝 (Real.log (S.c^3))) := by
  have k := S.pos
  have z : Tendsto (fun t=>S.atDate t/t) atTop (𝓝 ((S.c^3)⁻¹)):= by
    have e:=((tendsto_inv_atTop_zero.const_mul S.delay).const_add 1).div_const (S.c^3)
    rw [mul_zero,add_zero,one_div] at e
    apply e.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    simp only [atDate]
    field_simp
  have r:=(z.log (by positivity)).neg
  rw [Real.log_inv,neg_neg] at r
  apply r.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ), S.later.eventually (eventually_gt_atTop 0)]
    with t ht s
  rw [Real.log_div s.ne' ht.ne',neg_sub]

lemma data (l : Gives m Q U B) :
    Gives m (S.posAt Q) (S.vel U) (S.intercept m U B) := by
  intro i j
  have a : Tendsto (fun t=>Q t i - t • U i + Real.log t • Four.force m U i)
      atTop (𝓝 (B i)):= by
    apply tendsto_pi_nhds.mpr
    intro k
    simpa only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using l i k
  have h:=S.R.continuous.continuousAt.tendsto.comp (a.comp S.later)
  have d:=(((h.const_smul (S.c^2)).add_const S.base).add_const
    ((S.delay*S.c⁻¹) • S.R (U i))).add (S.clock.smul_const (S.c^2 • S.R (Four.force m U i)))
  have k:=S.pos
  rw [vel,forces _ _ (inv_pos.mpr k),inv_inv]
  apply (tendsto_pi_nhds.mp d j).congr'
  filter_upwards with t
  simp only [Function.comp_apply,map_add,map_sub,map_smul,posAt,send,
    Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,atDate]
  field_simp
  ring

end Shift

end LineNormal
