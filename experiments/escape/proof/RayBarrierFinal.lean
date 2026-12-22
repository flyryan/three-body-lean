import RayBarrierMotion

/-! The argument applies to every admitted launch, even with collinear instantaneous velocities. -/
namespace Three.RayBarrier
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve ExitColumn RealPhase.Data OpenBarrier LaunchChart SampleMode SampleWindow OpenImpulse OpenBox OpenPortal RayTest RayCenter OpenEntry RayRegion RaySeed
variable {m : Data} {v q b w Y : Point} {g d s t δ x y a u c : ℝ} {e n ℓ : V ℝ} {r : Snapshot} {H : Track} {h : Params → Track} {E : ℝ} {I : Set ℝ} {p l : ℝ → Triple}

lemma straight (a : Thin m r E ℓ n) (sc : Scales m g d 1)
    (p : Sol m g v b H) (z : ready m r n g d v b H) (f : Area m v) :
    pole v=0 := by
  have j : ∀ᶠ t in atTop,t ∈ times 1 d 1 := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t k
    simpa only [one_mul] using sc.ray (one_pow 2) t k
  have y : Geometry n (bodies m (run m g v b H 1 d 1 0)) := by
    rw [←RaySeed.physical,relative_bodies]
    exact z.2
  apply collinear (TailFlight.ordinary p sc (one_pow 2)).lift
    (show (0:ℝ)∈times 1 d 1 by norm_num [times]) j y f _ (RaySeed.thin a sc p z)
  simpa only [body_pair] using (show Tendsto
    (fun t => t⁻¹ • (run m g v b H 1 d 1 t).1) atTop (𝓝 v) from ExitWitness.limit p sc)

theorem locks (a : Thin m r E ℓ n) (sc : Scales m g d 1)
    (p : Sol m g v b H) (z : ready m r n g d v b H) (f : Area m v) :
    ∃ e, Ordered v e (first v) (second v) ∧ Irregular m (first v) (second v) := by
  obtain ⟨e,k⟩:=ordered f.acute (straight a sc p z f)
  exact ⟨e,k,f.irregular⟩

end
end Three.RayBarrier
