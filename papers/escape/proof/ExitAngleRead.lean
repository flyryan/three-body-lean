import ExitOffFinal

/-! A linear reading differentiates on any curve, including the impact and its center. -/
namespace Three.ExitAngle
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel 
variable {v q w Y : Point} {m : Data} {i j l : Edge} {s t δ g : ℝ} {ε : Edge → ℝ} {x y z : V ℝ}
  {X : ℝ → Point} {r a b u : ℝ}


lemma read {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : HasDerivAt X Y t) (A : Point →ₗ[ℝ] F) :
    HasDerivAt (fun t=>A (X t)) (A Y) t :=
  A.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t u

lemma vector {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {b : F} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ F] (u : HasDerivAt f b t) (A : F →ₗ[ℝ] P) :
    HasDerivAt (fun t=>A (f t)) (A b) t :=
  A.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t u

lemma center_rate (u : HasDerivAt X Y t) (v : Point) (i : Edge) :
    HasDerivAt (fun r=>center v (X r) i) (center v Y i) t :=
  read u (moment v i)

lemma impact_rate (u : HasDerivAt X Y t) (v : Point) (i : Edge) :
    HasDerivAt (fun r=>impact v i (X r)) (impact v i Y) t :=
  read u (impact v i)

lemma self_rate {f : ℝ → V ℝ} (a : HasDerivAt f x t) :
    HasDerivAt (fun s=>f s ⋆₃ f s) (2*(f t ⋆₃ x)) t := by
  have d (i : Fin 3) := (hasDerivAt_pi.mp a i).mul (hasDerivAt_pi.mp a i)
  convert! ((d 0).add (d 1)).add (d 2) using 1
  simp only [dot3]
  ring

lemma lift_rate (p : Scalene v) (u : HasDerivAt X Y t) (i : Edge) :
    HasDerivAt (fun r=>liftSq v (X r) i) (2*radial v (X t) i Y) t := by
  have h:=self_rate (impact_rate u v i)
  simp only [ExitKernel.length p,radial_impact p] at h
  have e:=h.div_const (speed v i)
  simp only [mul_div_cancel_left₀ _ (p.positive i).ne'] at e
  convert e using 1
  exact (mul_div_cancel_left₀ (2*radial v (X t) i Y) (p.positive i).ne').symm.trans
    (congrArg (fun z : ℝ => z / speed v i) (by ring))

end
end Three.ExitAngle
