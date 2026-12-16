module

public import ThreeBody.SpatialSignalIdentity
public import ThreeBody.SpatialFormula

/-! # Analyticity inside the verified series for the three-body motion -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Signal

open scoped ENNReal NNReal
variable {v : ℝ → Sphere} {a : ℕ → Sphere} {u : ℝ}

def expansionSeries (a : ℕ → Sphere) : FormalMultilinearSeries ℝ ℝ Sphere :=
  fun n => ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (a n)

lemma in_disk {t : ℝ} : t ∈ Metric.eball (0:ℝ) 1 ↔ |t| < 1 := by
  rw [Metric.mem_eball,edist_dist,dist_zero_right,Real.norm_eq_abs,ENNReal.ofReal_lt_one]

lemma series_on_disk (h : DiskData v a) :
    HasFPowerSeriesOnBall v (expansionSeries a) 0 1 := by
  refine ⟨?_,by norm_num,?_⟩
  · have hb : ((1 : ℝ≥0) : ℝ≥0∞) ≤ (expansionSeries a).radius := by
      apply FormalMultilinearSeries.le_radius_of_bound _ 3
      intro n
      simpa only [expansionSeries,ContinuousMultilinearMap.norm_mkPiRing,NNReal.coe_one,
        one_pow,mul_one] using h.coeff n
    simpa using hb
  intro y hy
  simpa only [zero_add,expansionSeries,ContinuousMultilinearMap.mkPiRing_apply,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin] using h.series y (in_disk.mp hy)

theorem analytic_series (h : DiskData v a) (hu : |u| < 1) :
    AnalyticAt ℝ v u :=
  (series_on_disk h).analyticAt_of_mem (in_disk.mpr hu)

end ThreeBody.Space.Signal
