import TwinFlipFinal

/-! Normalize the speed difference so that its linear part is the prescribed reading. -/
namespace Three.TwinLimit
noncomputable section
open RealPhase Filter Topology ExitPlane ImpulseSieve TailKernel TailChart TailFlight LaunchChart OpenBox OpenImpulse OpenPortal SampleWindow PathForce OpenReading OpenBarrier RealPhase.Data TwinFlip
variable {m : Data} {v x q b y z : Point} {g d s t : ℝ} {Q Z P R : ℝ → Point}
  {H : Track} {h : Params → Track} {J : Ideal Phase} {n : V ℝ} {δ E : ℝ} {ℓ : V ℝ} {r : Snapshot}


lemma length (v : Point) (j : Edge) :
    AnalyticAt ℝ (fun x => ImpulseSieve.speed x j) v := by
  have a : AnalyticAt ℝ (fun x : Point => x) v := analyticAt_id
  have c (i : Fin 3) : AnalyticAt ℝ (fun x => edgeAt x j i) v := by
    cases j
    · simp only [at_x]; exact PathForce.coord a _
    · simp only [at_y]; exact PathForce.coord a _
    · simp only [at_z,Pi.add_apply,at_x,at_y]
      exact (PathForce.coord a _).add (PathForce.coord a _)
  have d (i : Fin 3) := (c i).mul (c i)
  exact ((d 0).add (d 1)).add (d 2)

def quadratic (v : Point) : MixedRead.Test v where
  value x := balance x / 2
  linear := OpenReading.linear v
  smooth x := ((length x .x).sub (length x .y)).div analyticAt_const (by norm_num)
  shift t w := by rw [OpenReading.shift]; ring

lemma primary (a : Thin m r E ℓ n) (k : Scales m g d 1) (w : Window v)
    (e : balance v=0) (q : Point) :
    MixedSample.primary (Trace.ideal m r) n m g d v q (quadratic v) := by
  filter_upwards [OpenLock.lock a k w e q] with s l
  intro f Q Z u
  exact (l f Q Z u).mono fun t z => congrArg (fun r : ℝ => r/2) z

end
end Three.TwinLimit
