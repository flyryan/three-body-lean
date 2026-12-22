import ExitLineCenter

/-! Squared normalized distances and the physical inverse cubes. -/
namespace Three.ExitLine
noncomputable section
open RealPhase ImpulseGeometry ImpulseSieve ExitPlane
variable {q v w : Point} {m : Data} {δ h t : ℝ} {i j : Edge}


def radius (v q : Point) (s : ℝ) (i : Edge) := dist (line s v q) i/dist v i

lemma identity (p : Scalene v) (q : Point) (s : ℝ) (i : Edge) :
    radius v q s i ^ 2 = ExitPulse.normSq s (center v q i) (liftSq v q i) := by
  rw [radius,div_pow,←ratio p]
  simp only [RealPhase.dist,speed,norm2,Real.sq_sqrt (RealPhase.sq_nonneg _)]

lemma no_hit (p : Scalene v) (m : Data) (d : δ≠0) (s : ℝ) (i : Edge) :
    radius v (offset m v δ) s i ≠ 0 := by
  intro e
  have h:=identity p (offset m v δ) s i
  rw [e,zero_pow (by decide : (2:ℕ)≠0),ExitPulse.normSq] at h
  exact (add_pos_of_nonneg_of_pos (_root_.sq_nonneg _) (positive p m d i)).ne h

lemma away (p : Scalene v) (m : Data) (d : δ≠0) (s : ℝ) :
    Apart (line s v (offset m v δ)) := by
  intro i e
  apply no_hit p m d s i
  rw [radius,e,zero_div]

lemma normalize (p : Scalene v) (m : Data) (d : δ≠0) (s : ℝ) (i : Edge) :
    invCube (line s v (offset m v δ)) i = invCube v i / radius v (offset m v δ) s i ^ 3 := by
  rw [radius,div_pow,invCube,invCube,inv_pow,inv_pow]
  have a:=p.apart i
  have b:=away p m d s i
  field_simp

end
end Three.ExitLine
