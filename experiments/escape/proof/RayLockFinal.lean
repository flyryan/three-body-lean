import RayLockRead

/-! The allowed trajectories satisfy the same longitudinal reading throughout the neighborhood. -/
namespace Three.RayLock
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve ExitColumn RealPhase.Data OpenBarrier LaunchChart SampleMode SampleWindow OpenImpulse OpenBox OpenPortal RayTest RayCenter RayRegion RaySeed
variable {m : Data} {v q b w Y : Point} {g d s t δ x y a u c : ℝ} {e n ℓ : V ℝ} {r : Snapshot} {H : Track} {h : Params → Track} {E : ℝ}

def test (r : Ordered v e x y) : MixedRead.Test v where
  value := value x y
  linear := RayFrame.difference e x y
  smooth := smooth x y
  shift t w := shift r w t

theorem lock (th : Thin m r E ℓ n) (l : ℓ≠0) (w : Ordered v e x y)
    (irr : Irregular m x y) : RayTrial.property m r n v (test w) := by
  filter_upwards [fixed th l w irr] with z h
  intro g d b H sc p k
  exact (zero _ _ (h g d b H sc p k)).trans (zero x y (v:=v) (by
    rw [(readings w).1,(readings w).2,mul_comm])).symm

end
end Three.RayLock
