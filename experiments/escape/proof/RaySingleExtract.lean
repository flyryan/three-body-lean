import RayLockFinal

/-! A homogeneous quadratic reading recovers one component even when the correction vector grows. -/
namespace Three.RaySingle
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve ExitColumn RealPhase.Data OpenBarrier LaunchChart SampleMode SampleWindow OpenImpulse OpenBox OpenPortal RayTest RayCenter OpenSecant
variable {m : Data} {v q b w Y : Point} {g d s t δ x y a u c : ℝ} {e n ℓ : V ℝ} {r : Snapshot} {H : Track} {h : Params → Track} {B : MixedRead.Test v} {Q Z R D : ℝ → Point} {J : Ideal Phase}

lemma zero (B : MixedRead.Test v) : B.value 0=0 := by
  have k:=B.shift 1 0
  simp only [smul_zero,add_zero,map_zero,mul_zero,one_pow,one_mul] at k
  linear_combination -k

lemma exact_reading (B : MixedRead.Test v) (a : t ≠ 0)
    (h : B.value (v+t • w) = B.value v) (b : w=t • (Y-q)) :
    B.linear Y = B.linear q - B.value w := by
  rw [B.shift] at h
  have k : B.linear w = t*(B.linear Y-B.linear q) := by
    rw [b,map_smul,map_sub,smul_eq_mul]
  rw [k] at h
  apply mul_left_cancel₀ (pow_ne_zero 2 a)
  linear_combination h

theorem extract (B : MixedRead.Test v)
    (u : Tendsto R towards (𝓝 0)) (e : Tendsto D towards (𝓝 q))
    (h : ∀ᶠ t in towards, B.value (v+t • R t) = B.value v ∧
      R t=t • (Z t-D t)) :
    Tendsto (fun t => B.linear (Z t)) towards (𝓝 (B.linear q)) := by
  have r := (B.smooth 0).continuousAt.tendsto.comp u
  rw [zero] at r
  have a := (B.linear.continuous_of_finiteDimensional.continuousAt.tendsto.comp e).sub r
  rw [sub_zero] at a
  apply a.congr'
  filter_upwards [h,self_mem_nhdsWithin] with t k l
  exact (exact_reading B (show 0 < t from l).ne' k.1 k.2).symm

end
end Three.RaySingle
