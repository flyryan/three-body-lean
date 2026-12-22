import TailChartZoom

/-! Exact rescaling of both the affine logarithmic term and the nonlinear term. -/
namespace Three.TailChart
noncomputable section
open RealPhase PathForce TailKernel Filter Topology
variable {m : Data} {a b : Point} {k : ℝ} {H : Track}

theorem drive_scale (m : Data) (k : ℝ) (a b : Point) (s : J) :
    scale (drive m k a b) s =
      drive m (k * (s:ℝ)^2) a (translate m k a b s) := by
  funext i
  ext t
  change view (scale (drive m k a b) s) t i =
    view (drive m (k * (s:ℝ)^2) a (translate m k a b s)) t i
  rw [scale_value,drive_at,drive_at,translate,show ((s*t:J):ℝ)=(s:ℝ)*t from rfl]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  by_cases h : (s:ℝ)=0
  · simp [h]
  by_cases j : (t:ℝ)=0
  · simp [j]
  rw [Real.log_mul h j]
  ring

theorem scale_L (f : Track) (k : ℝ) (s : J) :
    scale (k • L f) s = (k * (s:ℝ)^2) • L (scale f s) := by
  funext i
  ext t
  change view (scale (k • L f) s) t i = view ((k * (s:ℝ)^2) • L (scale f s)) t i
  rw [scale_value, view_smul, view_smul, L_zoom, scale, L_smul, view_smul]
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem scale_add (f g : Track) (s : J) : scale (f+g) s = scale f s + scale g s := by
  funext i
  ext t
  change (s:ℝ)*(f i (s*t) + g i (s*t))=(s:ℝ)*f i (s*t)+(s:ℝ)*g i (s*t)
  rw [mul_add]

theorem Sol.rescale (u : Sol m k a b H) (s : J) :
    Sol m (k * (s:ℝ)^2) a (translate m k a b s) (scale H s) := by
  refine ⟨u.away, scale_safe u.safe s, ?_⟩
  have l := congrArg (fun h => scale h s) u.eq
  rw [u.R_scale]
  exact l.trans ((scale_add _ _ _).trans (congrArg₂ (·+·)
    (drive_scale m k a b s) (scale_L _ k s)))

theorem drive_zero (m : Data) (a : Point) : drive m 0 a 0 = 0 := by
  funext i
  simp [drive]

theorem translate_zero (m : Data) (k : ℝ) (a b : Point) : translate m k a b 0 = 0 := by
  rw [translate, show ((0:J):ℝ)=0 from rfl]
  simp

theorem translate_cont (m : Data) (k : ℝ) (a b : Point) :
    Continuous (translate m k a b) := by
  have d : Continuous (fun s : J => (s:ℝ)^2 * Real.log s) := by
    have c : Continuous (fun s : J => (s:ℝ)) := continuous_subtype_val
    simp only [sq,mul_assoc]
    exact c.mul (Real.continuous_mul_log.comp c)
  unfold translate
  fun_prop

end
end Three.TailChart
