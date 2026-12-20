import TailKernelIntegral

/-! A bounded family of weighted averages as the endpoint moves. -/
namespace Three.TailKernel
noncomputable section
open PathForce RealPhase Filter Topology Set MeasureTheory
variable {f g : Seg} {a b : J}

def nested (f : Seg) : C(J, Seg) :=
  ContinuousMap.curry (⟨fun p : J × J => f (p.1 * p.2),
    f.continuous.comp (continuous_fst.mul continuous_snd)⟩ : C(J × J, ℝ))

theorem nested_def (f : Seg) (r : J) : nested f r = f.comp (zoom r) := rfl

def avgL (w : Seg) : Seg →ₗ[ℝ] Seg where
  toFun f := ⟨fun r => mean (w * nested f r),
    mean.continuous.comp (continuous_const.mul (nested f).continuous)⟩
  map_add' f g := by
    ext r
    change mean (w * (nested f r + nested g r)) = mean (w * nested f r) + mean (w * nested g r)
    rw [mul_add, map_add]
  map_smul' c f := by
    ext r
    change mean (w * c • nested f r) = c • mean (w * nested f r)
    rw [mul_smul_comm, map_smul]

theorem nested_le (f : Seg) (r : J) : ‖nested f r‖ ≤ ‖f‖ :=
  ((nested f r).norm_le (norm_nonneg f)).mpr fun u => f.norm_coe_le_norm (r*u)

def avg (w : Seg) : Seg →L[ℝ] Seg := (avgL w).mkContinuous (‖mean‖ * ‖w‖) fun f => by
  rw [mul_assoc]
  apply ((avgL w f).norm_le (by positivity)).mpr
  intro r
  exact (mean.le_opNorm (w * nested f r)).trans
    (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (nested_le f r) (norm_nonneg w))) (norm_nonneg _))

theorem avg_value (f w : Seg) (r : J) : avg w f r = mean (w * f.comp (zoom r)) := rfl

def K (f : Seg) : Seg := ((2:ℝ) • (coordR ^ 2)) * avg (1 - coordR ^ 2) f

theorem K_value (f : Seg) (r : J) :
    K f r = (2 : ℝ) * (r:ℝ)^2 * mean ((1 - coordR ^ 2) * f.comp (zoom r)) := by
  simp only [K, ContinuousMap.mul_apply, ContinuousMap.smul_apply, ContinuousMap.pow_apply,
    smul_eq_mul, avg_value]
  rfl

theorem K_at {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {x : Y} {u : Y → Seg} (h : AnalyticAt ℝ u x) :
    AnalyticAt ℝ (fun y => K (u y)) x := by
  have c : AnalyticAt ℝ (fun _ : Y => (2 : ℝ) • (coordR ^ 2)) x := analyticAt_const
  exact c.mul (((avg (1 - coordR ^ 2)).analyticAt _).comp h)

theorem K_zero (f : Seg) : K f 0 = 0 := by
  rw [K_value, show ((0:J):ℝ) = 0 from rfl]
  ring

theorem K_zoom (f : Seg) (r s : J) :
    K f (r*s) = (r:ℝ)^2 * K (f.comp (zoom r)) s := by
  have e : (f.comp (zoom r)).comp (zoom s) = f.comp (zoom (r*s)) := by
    ext t
    change f (r*(s*t)) = f (r*s*t)
    rw [mul_assoc]
  rw [K_value, K_value, e, show ((r*s:J):ℝ) = (r:ℝ)*s from rfl]
  ring

theorem K_smul (f : Seg) (c : ℝ) : K (c • f) = c • K f := by
  rw [K,K,map_smul,mul_smul_comm]

end
end Three.TailKernel
