import ExitImpulseFactors

/-! The full derivative on one edge before applying the mass coefficients. -/
namespace Three.ExitImpulse
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle
variable {v q w Y : Point} {m : Data} {i j l : Edge} {s t δ g : ℝ} {ε : Edge → ℝ} {x y z : V ℝ}
  {X : ℝ → Point} {r a b u : ℝ}


def piece (v q : Point) (i : Edge) :=
  (size v q i)⁻¹ • edgeAt v i + tilt v q i • beta v q i

def diff (v q : Point) (i : Edge) (Y : Point) :=
  tilt v q i • bend v q i Y + (size v q i)⁻¹^3 • short v q i Y +
  (center v q i*(size v q i)⁻¹^3) • tall v q i Y

lemma combine (a : liftSq v q i ≠0) (Y : Point) :
    diff v q i Y =
      ((size v q i)⁻¹^3*(-(center v q i*center v Y i)-radial v q i Y)) • edgeAt v i +
      (tilt v q i • bend v q i Y +
      ((size v q i)⁻¹^3*(center v q i*radial v q i Y-liftSq v q i*center v Y i)) • beta v q i) := by
  have e : liftSq v q i • beta v q i=impact v i q := by
    rw [beta,smul_inv_smul₀ a]
  rw [diff,tall_apply,short_apply,←e]
  funext j
  simp only [Pi.add_apply,Pi.neg_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

lemma edge_rate (p : Scalene v) (u : HasDerivAt X Y t)
    (e : Apart (X t)) (a : liftSq v (X t) i ≠0) :
    HasDerivAt (fun s=>piece v (X s) i) (diff v (X t) i Y) t := by
  rw [combine a]
  exact ((inv_rate p u e i).smul_const _).add ((tilt_rate p u e i).smul (beta_rate p u a))

end
end Three.ExitImpulse
