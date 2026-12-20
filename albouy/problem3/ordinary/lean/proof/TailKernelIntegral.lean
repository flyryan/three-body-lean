import PathForceFinal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Analytic scalar integration on a compact parameter interval. -/
namespace Three.TailKernel
noncomputable section
open PathForce RealPhase Filter Topology Set MeasureTheory

abbrev J := ↥unitInterval
abbrev Seg := C(J, ℝ)

def clip (r : ℝ) : J := projIcc 0 1 zero_le_one r

theorem clip_eq {r : ℝ} (h : r ∈ unitInterval) : clip r = ⟨r,h⟩ :=
  projIcc_of_mem zero_le_one h

theorem clip_coe (r : J) : clip (r:ℝ) = r := clip_eq r.property

theorem continuous_clip : Continuous clip := continuous_projIcc (h:=zero_le_one)

def coordR : Seg := ⟨fun r => (r:ℝ), continuous_subtype_val⟩

def logR : Seg :=
  ⟨fun r => (r:ℝ) * Real.log r, Real.continuous_mul_log.comp continuous_subtype_val⟩

def zoom (s : J) : C(J,J) := ⟨fun u => s * u, continuous_const.mul continuous_id⟩

def area (f : Seg) (r : ℝ) := ∫ t in (0:ℝ)..r, f (clip t)

theorem integrable (f : Seg) (a b : ℝ) :
    IntervalIntegrable (fun t => f (clip t)) volume a b :=
  (f.continuous.comp continuous_clip).intervalIntegrable a b

theorem rate (f : Seg) (r : ℝ) : HasDerivAt (area f) (f (clip r)) r := by
  have c : Continuous (fun t => f (clip t)) := f.continuous.comp continuous_clip
  exact intervalIntegral.integral_hasDerivAt_right (integrable f 0 r)
    (c.stronglyMeasurable.stronglyMeasurableAtFilter) c.continuousAt

def meanL : Seg →ₗ[ℝ] ℝ where
  toFun f := area f 1
  map_add' f g := intervalIntegral.integral_add (integrable f 0 1) (integrable g 0 1)
  map_smul' c f := intervalIntegral.integral_const_mul c (fun t => f (clip t))

def mean : Seg →L[ℝ] ℝ := meanL.mkContinuous 1 fun f => by
  have h : ‖area f 1‖ ≤ ‖f‖ * |(1:ℝ)-0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => f.norm_coe_le_norm (clip x)
  change ‖area f 1‖ ≤ _
  simpa using h

theorem mean_def (f : Seg) : mean f = area f 1 := rfl

theorem stretch (f : Seg) (r : J) :
    area f r = (r:ℝ) * mean (f.comp (zoom r)) := by
  by_cases z : (r:ℝ) = 0
  · simp [z, area]
  have h : mean (f.comp (zoom r)) = ∫ t in (0:ℝ)..1, f (clip (r*t)) := by
    rw [mean_def,area]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    change f (zoom r (clip t)) = f (clip (r*t))
    rw [clip_eq ht, clip_eq (unitInterval.mul_mem r.property ht)]
    rfl
  rw [h, intervalIntegral.integral_comp_mul_left (fun t => f (clip t)) z,
    mul_zero, mul_one, smul_eq_mul, mul_inv_cancel_left₀ z]
  rfl

end
end Three.TailKernel
