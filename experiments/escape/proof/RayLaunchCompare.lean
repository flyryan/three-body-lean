import RayAngleFinal

/-! An exact quadratic comparison lets the unperturbed first variation cancel. -/
namespace Three.RayLaunch
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve ExitColumn RealPhase.Data OpenBarrier LaunchChart SampleMode SampleWindow OpenImpulse OpenBox OpenPortal RayTest RayCenter RayFrame
variable {m : Data} {v q b w Y : Point} {g d s t δ x y a u c : ℝ} {e n ℓ : V ℝ} {r : Snapshot} {H : Track} {h : Params → Track} {F G : ℝ → Point} {B : MixedRead.Test v}

lemma divide (B : MixedRead.Test v) (U V : Point) (j : t≠0) :
    (B.value (v+t • U) - B.value (v+t • V))/t^2 =
      B.linear (t⁻¹ • (U-V)) + (B.value U-B.value V) := by
  rw [B.shift,B.shift,map_smul,map_sub,smul_eq_mul]
  field_simp
  ring

lemma compare (B : MixedRead.Test v) (p : Tendsto F towards (𝓝 w))
    (q : Tendsto G towards (𝓝 w)) (a : Tendsto (fun t => t⁻¹ • (F t-G t)) towards (𝓝 Y)) :
    Tendsto (fun t => (B.value (v+t • F t)-B.value (v+t • G t))/t^2)
      towards (𝓝 (B.linear Y)) := by
  have c := (B.smooth w).continuousAt.tendsto
  have h := (c.comp p).sub (c.comp q)
  rw [sub_self] at h
  have l := (B.linear.continuous_of_finiteDimensional.continuousAt.tendsto.comp a).add h
  rw [add_zero] at l
  apply l.congr'
  filter_upwards [self_mem_nhdsWithin] with t h
  exact (divide B _ _ (show (0:ℝ)<t from h).ne').symm

end
end Three.RayLaunch
