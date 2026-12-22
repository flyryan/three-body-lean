import BoundaryRootFinal

/-! Closest points to the complement are exposed limits. -/
namespace Three.BoundaryAll
noncomputable section
open MvPolynomial Filter Topology Set SampleCritical SampleSwap SamplePoint BoundaryFocus BoundaryRoot
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι]


variable {S : Set ℝ} {y c : ℝ}

lemma nearest (h : y∈closure S) (v : c∉closure S) :
    ∃ w, exposed S w ∧ dist w y ≤ 2*dist c y := by
  let T := closure S ∩ Metric.closedBall c (dist y c)
  have t : y∈T := ⟨h,Metric.mem_closedBall.mpr le_rfl⟩
  have k : IsCompact T := (isCompact_closedBall c (dist y c)).inter_left isClosed_closure
  obtain ⟨u,d,j⟩ := k.exists_isMinOn ⟨_,t⟩ (show Continuous (fun w=>dist w c) from continuous_id.dist continuous_const).continuousOn
  have f : dist u c≤dist y c := Metric.mem_closedBall.mp d.2
  refine ⟨u,⟨d.1,c,fun e=>v (by rw [e];exact d.1),?_⟩,?_⟩
  · intro x a
    have z : dist u c ≤ dist x c := by
      rcases le_total (dist x c) (dist y c) with e|e
      · exact j ⟨subset_closure a,Metric.mem_closedBall.mpr e⟩
      exact f.trans e
    rw [Real.dist_eq,Real.dist_eq] at z
    exact sq_le_sq.mpr z
  rw [dist_comm y c] at f
  exact (dist_triangle _ c _).trans (by linarith)

lemma inside {g : ℝ → ℝ} (e : ∀ w,exposed S w → g w=0) (h : y∈closure S)
    (k : ContinuousAt g y) (j : g y ≠ 0) : y∈interior (closure S) := by
  obtain ⟨ε,d,q⟩ := Metric.eventually_nhds_iff.mp (k.eventually_ne j)
  apply mem_interior_iff_mem_nhds.mpr
  refine Metric.mem_nhds_iff.mpr ⟨ε/2,by positivity,?_⟩
  intro c v
  by_contra n
  obtain ⟨w,a,b⟩:=nearest h n
  have r : dist c y < ε/2 := Metric.mem_ball.mp v
  exact q (by linarith : dist w y<ε) (e _ a)

end
end Three.BoundaryAll
