module

public import ThreeBody.SpatialSignalSeries

/-! # Projecting the analytic series to time and moment of inertia -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Signal

open scoped RealInnerProductSpace
attribute [local fun_prop] L_smooth ContDiffAt.inner

lemma stamp_analytic (v : Sphere) (hh : 0 < v.2.2) : AnalyticAt ℝ stamp v := by
  apply ContDiffAt.analyticAt
  exact ((contDiffAt_snd.snd.inv hh.ne').mul contDiffAt_snd.fst)

lemma analytic_size (M : Masses) (P : Triple3) : AnalyticAt ℝ M.spread P := by
  apply ContDiffAt.analyticAt
  unfold Masses.spread Masses.relative
  fun_prop

lemma analytic_position (M : Masses) (z : Phase) : AnalyticAt ℝ (pos M) z := by
  apply ContDiffAt.analyticAt
  unfold pos centered Q Masses.center
  fun_prop

lemma projected_analytic (M : Masses) (v : Sphere) (hh : 0 < v.2.2) :
    AnalyticAt ℝ (fun p => M.spread (projected M p)) v := by
  have hu : AnalyticAt ℝ (fun p : Sphere => p.2.2⁻¹ • p.1) v :=
    ContDiffAt.analyticAt ((contDiffAt_snd.snd.inv hh.ne').smul contDiffAt_fst)
  have hp : AnalyticAt ℝ (projected M) v :=
    (analytic_position M _).comp hu
  exact (analytic_size M _).comp hp

end ThreeBody.Space.Signal
