import ExitVariationFinal

/-! The free solution and its Newtonian forcing. -/
namespace Three.ExitFlight
noncomputable section
open RealPhase (Point Data edgeAt edge_deriv)
open Filter Topology PathForce TailKernel TailChart TailFlight ExitPlane ExitVariation 
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {h u : Params → Track}


lemma safe (p : Scalene v) (m : Data) (e : δ≠0) : TailChart.Free v (offset m v δ) := by
  intro r i
  by_cases z : (r:ℝ)=0
  · simpa only [z,sq,zero_mul,zero_smul,add_zero] using p.apart i
  have a := ExitLine.away p m e (((r:ℝ)^2)⁻¹) i
  have h : (r:ℝ)^2 • ExitLine.line (((r:ℝ)^2)⁻¹) v (offset m v δ) =
      v+(r:ℝ)^2 • offset m v δ := by
    rw [ExitLine.line,smul_add,smul_smul,mul_inv_cancel₀ (pow_ne_zero 2 z),one_smul]
  rw [←h,dist_smul]
  exact mul_ne_zero (abs_ne_zero.mpr (pow_ne_zero _ z)) a

lemma solution (p : TailChart.Free v q) (m : Data) :
    Sol m 0 v q (drive m 0 v q) :=
  ⟨p.away,p.safe m,by simp⟩

theorem free_rate (w : Sol m 0 v q H) (g : ℝ) (k : -3<T) :
    HasDerivAt (vel m g v H) (g • A m (ExitLine.line (T+4) v q)) T := by
  have h := second_raw m g v H k
  rw [←index_def k,←w.force,norm_pos w k,positive m (sq_pos_of_pos (clock_pos k)),
    index_def,smul_smul] at h
  rw [show g*clock T^4*((clock T ^ 2)⁻¹)^2=g by
    have n := (clock_pos k).ne'
    field_simp] at h
  simpa only [pos,zero_mul,mul_zero,zero_smul,add_zero,ExitLine.line] using h

end
end Three.ExitFlight
