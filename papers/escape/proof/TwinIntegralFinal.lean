import TwinIntegralReference

/-! The third-order paired measurement forces an algebraic primitive of a directional derivative. -/
namespace Three.TwinIntegral
noncomputable section
open RealPhase Filter Topology ExitPlane ImpulseSieve TailKernel TailChart TailFlight LaunchChart OpenBox OpenImpulse OpenPortal SampleWindow MixedRead MixedSample ExitFamily
variable {m : Data} {v x q b y z : Point} {g d s t : ℝ} {Q Z P R : ℝ → Point}
  {H : Track} {h : Params → Track} {J : Ideal Phase} {n : V ℝ} {T : Point →ₗ[ℝ] Point} {B : MixedRead.Test v}


def response (m : Data) (v b q : Point) (g : ℝ) (L : Point →ₗ[ℝ] ℝ) (s : ℝ) :=
  L (TwinChange.slope m g v b q s)

theorem primitive (c : TailChart.Branch m v q h) (p : Apart v)
    (u : OpenEquation.samples J n m g d v b q h)
    (z₀ : symmetric T m g v q h)
    (j : primary J n m g d v q B) (k : auxiliary T m g v q B) :
    OpenTest.primitive (response m v b q g B.linear) := by
  refine ⟨_,?_,MixedSample.equation p j k (witness c p u z₀ B)⟩
  filter_upwards [TwinChange.derivative c p g b] with s r
  exact ExitAngle.read r B.linear

theorem directional (c : TailChart.Branch m v q h) (p : Apart v)
    (u : OpenEquation.samples J n m g d v b q h)
    (z₀ : symmetric T m g v q h)
    (j : primary J n m g d v q B) (k : auxiliary T m g v q B) :
    ∃ f : ℝ → ℝ, OpenTest.primitive f ∧
      ∀ᶠ s in atTop, HasDerivAt (fun t : ℝ =>
        let X := ExitLine.line s v q + t • b
        B.linear (OpenRegular.field m v g (X,U m v g X))) (f s) 0 := by
  refine ⟨_,primitive c p u z₀ j k,?_⟩
  filter_upwards [OpenRay.late p q] with s w
  exact TwinChange.direction p g b w B.linear

end
end Three.TwinIntegral
