import PoleChartRegular

/-! Rates of vector products along a physical line. -/
namespace Three.PoleChart
noncomputable section
open Filter Topology PoleClock PoleEllipse


variable {v w : V ℝ} {f g : ℝ → V ℝ}

lemma dot_rate (a : HasDerivAt f v 0) (b : HasDerivAt g w 0) :
    HasDerivAt (fun t => f t ⋆₃ g t) (v ⋆₃ g 0 + f 0 ⋆₃ w) 0 := by
  have h (i : Fin 3) := (hasDerivAt_pi.mp a i).mul (hasDerivAt_pi.mp b i)
  convert! ((h 0).add (h 1)).add (h 2) using 1
  unfold dot3
  ring

lemma cross_rate (a : HasDerivAt f v 0) (b : HasDerivAt g w 0) :
    HasDerivAt (fun t => f t ×₃ g t) ((v ×₃ g 0) + (f 0 ×₃ w)) 0 := by
  have h (i j : Fin 3) := ((hasDerivAt_pi.mp a i).mul (hasDerivAt_pi.mp b j)).sub
    ((hasDerivAt_pi.mp a j).mul (hasDerivAt_pi.mp b i))
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · convert! h 1 2 using 1
    simp [cross];ring
  · convert! h 2 0 using 1
    simp [cross];ring
  · convert! h 0 1 using 1
    simp [cross];ring

lemma len_rate (a : HasDerivAt f v 0) (e : f 0 ≠ 0) :
    HasDerivAt (fun t => len (f t)) (f 0 ⋆₃ v / len (f 0)) 0 := by
  have h := (dot_rate a a).sqrt (sq_positive e).ne'
  rw [dot_comm v,← two_mul,mul_div_mul_left _ _ two_ne_zero] at h
  exact h

lemma affine {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (z v : E) :
    HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z

theorem directional {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {r : E → F} {z D : E} {d : F}
    (c : DifferentiableAt ℝ r z) (h : HasDerivAt (fun t : ℝ => r (z + t • D)) d 0) :
    fderiv ℝ r z D = d := by
  have e : DifferentiableAt ℝ r (z+(0:ℝ) • D) := by simpa
  exact (by simpa only [zero_smul,add_zero] using
    ((e.hasFDerivAt.comp_hasDerivAt (0:ℝ) (affine z D))).unique h)

end
end Three.PoleChart
