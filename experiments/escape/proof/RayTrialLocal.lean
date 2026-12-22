import RayBarrierFinal

/-! Restore the terminal data with an arbitrary prescribed neighborhood condition. -/
namespace Three.RayTrial
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve ExitColumn RealPhase.Data OpenBarrier LaunchChart SampleMode SampleWindow OpenImpulse OpenBox OpenPortal RayTest RayCenter RaySeed
variable {m : Data} {v q b w Y : Point} {g d s t δ x y a u c : ℝ} {e n ℓ : V ℝ} {r : Snapshot} {H : Track} {h : Params → Track} {ζ : Point} {T : Point →ₗ[ℝ] Point} {B : MixedRead.Test v} {Q Z : ℝ → Point} {F : Point → Prop} {E : ℝ}

lemma restore (w : ∀ᶠ z in 𝓝 v, F z) (a : Portal m 1 (ζ,v)) :
    ∀ᶠ u in 𝓝 ((0,ζ,v):Bundle), F (a.W u).2 ∧
      ∃ b H, Sol m u.1 (a.W u).2 b H ∧ entry m u.1 (a.W u).2 b H 1 = u.2 := by
  have k : Tendsto (fun u => (a.W u).2) (𝓝 ((0,ζ,v):Bundle)) (𝓝 v) := by
    simpa only [a.W0] using a.anaW.continuousAt.snd.tendsto
  filter_upwards [k.eventually w,a.points] with z h p
  obtain ⟨⟨H,r,e⟩,j⟩ := p
  refine ⟨h,base 1 (a.W z),H,?_,?_⟩
  · simpa only [top,one_smul] using r
  have f := entry_eq (one_pow 2) m z.1 (a.W z) H
  rw [e] at f
  simpa only [top,one_smul] using f.trans j


end
end Three.RayTrial
