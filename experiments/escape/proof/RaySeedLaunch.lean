import RaySeedPlace

/-! A launch in the invariant hull with the required plane data. -/
namespace Three.RaySeed
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve ExitColumn RealPhase.Data OpenBarrier LaunchChart SampleMode SampleWindow OpenImpulse OpenBox OpenPortal RayTest RayCenter ExitNormal OpenEntry
variable {m : Data} {v q b w Y : Point} {g d s t δ x y a u c : ℝ} {e n ℓ : V ℝ} {r : Snapshot} {H : Track} {h : Params → Track} {z z' : State} {E : ℝ}

def ready (m : Data) (r : Snapshot) (n : V ℝ) (g d : ℝ) (v b : Point) (H : Track) :=
  Trace.ideal m r ≤ RingHom.ker (RealPhase.observe (run m g v b H 1 d 1 0)) ∧
  place n (run m g v b H 1 d 1 0)

lemma relax (k : OpenTransfer.seed m r n g d v b H) :
    ready m r n g d v b H := ⟨k.1.2,of_mode k.2⟩

lemma hull (sc : Scales m g d 1) (p : Sol m g v b H) (z : ready m r n g d v b H) :
    bodies m (run m g v b H 1 d 1 0) ∈ Trace.hull m r := by
  have i : (0:ℝ) ∈ times 1 d 1 := by norm_num [times]
  exact ⟨Trace.valid (TailFlight.ordinary p sc (one_pow 2)).lift _ (Trace.holds i),
    by simpa only [relative_bodies] using z.1⟩

theorem thin (u : Thin m r E ℓ n) (sc : Scales m g d 1)
    (p : Sol m g v b H) (z : ready m r n g d v b H) :
    Thin m (bodies m (run m g v b H 1 d 1 0)) E ℓ n := by
  have c:=hull sc p z
  exact ⟨Trace.level u.1 c,fun l=>u.2 (Set.Subset.trans l
    (Trace.smallest (Trace.level u.1) (Trace.closed u.1) (Trace.persistent m r) c))⟩

end
end Three.RaySeed
