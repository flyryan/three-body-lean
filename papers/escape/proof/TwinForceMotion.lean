import TailFixedFinal

/-! A force symmetry that fixes the velocity fixes the launch with zero intercept. -/
namespace Three.TwinForce
noncomputable section
open RealPhase Filter Topology ExitPlane ImpulseSieve TailKernel TailChart TailFlight LaunchChart OpenBox OpenImpulse OpenPortal SampleWindow ExitFamily MixedRead MixedSample OpenBarrier RealPhase.Data
variable {m : Data} {v x q b y z : Point} {g d s t : ℝ} {Q Z P R : ℝ → Point}
  {H : Track} {h : Params → Track} {J : Ideal Phase} {n : V ℝ} {T : Point →ₗ[ℝ] Point} {B : MixedRead.Test v} {r : Snapshot} {δ : ℝ}


lemma displaced (a : TailAction.Good m T) (u : T v=v) (δ : ℝ) :
    T (offset m v δ)=offset m v δ := by
  rw [offset,map_smul,a.force,u]

theorem symmetric (a : TailAction.Good m T) (k : Scales m g d 1)
    (u : T v=v) (j : T q=q) (c : TailChart.Branch m v q h) :
    TwinIntegral.symmetric T m g v q h := by
  filter_upwards [eventually_gt_atTop (1:ℝ)] with s e
  filter_upwards [(ExitFlight.solution_near c g 0).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ))),self_mem_nhdsWithin] with t l i
  have y : T (q+t • (0:Point)) = q+t • (0:Point) := by simp only [smul_zero,add_zero,j]
  exact TailFixed.at_time a (OpenLock.units k i) l u y (show -3<s-4 by linarith)

lemma reflected (a : TailAction.Good m T) (k : Scales m g d 1) (w : Window v)
    (e : Ahead v (ExitLine.line s v q)) (f : Portal m 1 (ExitLine.line s v q,v))
    (l : ∀ᶠ t in towards, MixedGraph.mirror T v q (U m v g) s t (Q t) (Z t)) :
    ∀ᶠ t in towards, T (f.W (OpenReading.test m g v Q Z t)).2 =
      (f.W (OpenReading.test m g v Q Z t)).2 := by
  have u := MixedSample.other l
  have z := (MixedRead.input_smooth w.apart e m g).continuousAt.tendsto.comp
    (vanishes.prodMk_nhds u)
  rw [MixedRead.input_zero] at z
  filter_upwards [z.eventually (OpenLock.restore w f),l,self_mem_nhdsWithin] with t j r₀ i
  obtain ⟨_,b,H,p,r⟩ := j
  exact TailFixed.velocity a (OpenLock.units k i) p (by
    erw [r]
    exact ⟨r₀.1,r₀.2.1⟩)

end
end Three.TwinForce
