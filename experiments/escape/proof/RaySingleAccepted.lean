import RaySingleExtract

/-! The moving base in the inverse launch map gives the same limit for every selection. -/
namespace Three.RaySingle
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve ExitColumn RealPhase.Data OpenBarrier LaunchChart SampleMode SampleWindow OpenImpulse OpenBox OpenPortal RayTest RayCenter OpenSecant
variable {m : Data} {v q b w Y : Point} {g d s t δ x y a u c : ℝ} {e n ℓ : V ℝ} {r : Snapshot} {H : Track} {h : Params → Track} {B : MixedRead.Test v} {Q Z R D : ℝ → Point} {J : Ideal Phase}

theorem read (B : MixedRead.Test v) (p : Apart v) (e : Ahead v (ExitLine.line s v q))
    (a : Portal m 1 (ExitLine.line s v q,v))
    (h : ∀ᶠ t in towards, accepted J n d v q (U m v g) s t (Q t) (Z t))
    (l : MixedRead.candidate a g B Q Z) :
    Tendsto (fun t => B.linear (Z t)) towards (𝓝 (B.linear (drift a g))) := by
  unfold MixedRead.candidate at l
  have r := OpenBox.velocity h p e
  have b := (pair h).1
  refine extract B (second_approx a e b r) (quotient a e b r) ?_
  have f := (OpenBox.launch h p e).eventually (OpenPortal.rate_eq a g)
  filter_upwards [l,f,self_mem_nhdsWithin] with t k u y
  have c : t ≠ 0 := (show 0 < t from y).ne'
  have j : (a.W (OpenReading.test m g v Q Z t)).2 =
      rate v (U m v g) t (Q t) (Z t) - t • corr a g (OpenReading.test m g v Q Z t) := u t rfl
  constructor
  · rw [j,SampleWindow.rate,add_sub_assoc,←smul_sub] at k
    exact k
  change U m v g (Q t) + t • Z t - corr a g (OpenReading.test m g v Q Z t) =
    t • (Z t - t⁻¹ • (corr a g (OpenReading.test m g v Q Z t) - U m v g (Q t)))
  rw [smul_sub,smul_inv_smul₀ c]
  abel


end
end Three.RaySingle
