import OpenReadingQuadratic

/-! A shared terminal speed equality forces the same reading for every accepted choice. -/
namespace Three.OpenReading
noncomputable section
open RealPhase Filter Topology SampleMode SampleWindow OpenImpulse OpenBox TailKernel TailChart TailFlight TailPair LaunchChart OpenPortal ImpulseSieve ExitPlane OpenSecant
variable {v q x z : Point} {m : Data} {n : V ℝ} {s t g d : ℝ} {J : Ideal Phase}
  {Q Z : ℝ → Point} {p : State} {u : Bundle} {R : ℝ → Point} {w : Point}


def test (m : Data) (g : ℝ) (v : Point) (Q Z : ℝ → Point) (t : ℝ) : Bundle :=
  (g*t,Q t,rate v (U m v g) t (Q t) (Z t))

theorem read (p : Apart v) (e : Ahead v (ExitLine.line s v q))
    (a : Portal m 1 (ExitLine.line s v q,v))
    (h : ∀ᶠ t in towards, accepted J n d v q (U m v g) s t (Q t) (Z t))
    (l : ∀ᶠ t in towards, balance (a.W (test m g v Q Z t)).2 = balance v) :
    Tendsto (fun t => difference v (Z t)) towards (𝓝 (difference v (drift a g))) := by
  have r := velocity h p e
  have b := (pair h).1
  refine extract (second_approx a e b r) (quotient a e b r) ?_
  have f := (OpenBox.launch h p e).eventually (OpenPortal.rate_eq a g)
  filter_upwards [l,f,self_mem_nhdsWithin] with t k u y
  have c : t ≠ 0 := (show 0 < t from y).ne'
  have j : (a.W (test m g v Q Z t)).2 =
      rate v (U m v g) t (Q t) (Z t) - t • corr a g (test m g v Q Z t) := u t rfl
  constructor
  · rw [j,SampleWindow.rate,add_sub_assoc,←smul_sub] at k
    exact k
  change U m v g (Q t) + t • Z t - corr a g (test m g v Q Z t) =
    t • (Z t - t⁻¹ • (corr a g (test m g v Q Z t) - U m v g (Q t)))
  rw [smul_sub,smul_inv_smul₀ c]
  abel

end
end Three.OpenReading
