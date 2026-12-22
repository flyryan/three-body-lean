import RaySingleAccepted

/-! A common terminal quadratic equality forces an algebraic primitive for the projected field. -/
namespace Three.RaySingle
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve ExitColumn RealPhase.Data OpenBarrier LaunchChart SampleMode SampleWindow OpenImpulse OpenBox OpenPortal RayTest RayCenter OpenSecant
variable {m : Data} {v q b w Y : Point} {g d s t δ x y a u c : ℝ} {e n ℓ : V ℝ} {r : Snapshot} {H : Track} {h : Params → Track} {B : MixedRead.Test v} {Q Z R D : ℝ → Point} {J : Ideal Phase}

def projected (B : MixedRead.Test v) (m : Data) (g : ℝ) (s : Point) :=
  B.linear (OpenRegular.field m v g (s,U m v g s))

theorem primitive (p : Apart v) (c : TailChart.Branch m v q h)
    (u : OpenEquation.samples J n m g d v b q h)
    (l : MixedSample.primary J n m g d v q B) :
    OpenTest.primitive (fun s=>projected B m g (ExitLine.line s v q)) := by
  let f := fun s => B.linear (OpenResponse.C m g v b q h s)
  refine ⟨f,?_,?_⟩
  · filter_upwards [OpenResponse.correction p c g b] with s j
    exact ExitAngle.read j B.linear
  apply SampleWindow.equation (F:=B.linear) (J:=J) (n:=n) (d:=d) (q:=q)
    (OpenImpulse.measurable m v g) (fun {_ _} t => MixedGraph.scalar B.linear t)
  filter_upwards [OpenPortal.charts p m q,OpenRay.late p q,
    OpenEquation.witness p c u,OpenResponse.limit p c g b,l] with s z e w r k
  obtain ⟨a⟩ := z
  refine ⟨w.mono fun t y => ⟨_,_,y⟩,?_⟩
  have t := read B p e a w (k a _ _ w)
  have j : f s = B.linear (drift a g) :=
    tendsto_nhds_unique (B.linear.continuous_of_finiteDimensional.continuousAt.tendsto.comp r) t
  rw [j]
  intro Q Z y
  exact read B p e a y (k a Q Z y)

end
end Three.RaySingle
