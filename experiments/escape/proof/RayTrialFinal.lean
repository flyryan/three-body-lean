import RayTrialMirror

/-! Transfer any local terminal equality for launches in the hull to all polynomial sampling choices. -/
namespace Three.RayTrial
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve ExitColumn RealPhase.Data OpenBarrier LaunchChart SampleMode SampleWindow OpenImpulse OpenBox OpenPortal RayTest RayCenter RaySeed
variable {m : Data} {v q b w Y : Point} {g d s t δ x y a u c : ℝ} {e n ℓ : V ℝ} {r : Snapshot} {H : Track} {h : Params → Track} {ζ : Point} {T : Point →ₗ[ℝ] Point} {B : MixedRead.Test v} {Q Z : ℝ → Point} {F : Point → Prop} {E : ℝ}

def property (m : Data) (r : Snapshot) (n : V ℝ) (v : Point) (B : MixedRead.Test v) :=
  ∀ᶠ z in 𝓝 v, ∀ (g d : ℝ) (b : Point) (H : Track),
    Scales m g d 1 → Sol m g z b H → ready m r n g d z b H → B.value z=B.value v

theorem primary (sc : Scales m g d 1) (w : Apart v)
    (p : property m r n v B) (q : Point) :
    MixedSample.primary (Trace.ideal m r) n m g d v q B := by
  filter_upwards [OpenRay.late w q] with s e
  intro a Q Z u
  have l := OpenBox.launch u w e
  filter_upwards [l.eventually (restore p a),u,self_mem_nhdsWithin] with t f k j
  obtain ⟨p,b,H,y,i⟩ := f
  have c := k.1
  rw [← mul_smul] at c
  exact p _ _ _ _ (OpenLock.units sc j) y (relax (OpenLock.chosen_entry i c))

end
end Three.RayTrial
