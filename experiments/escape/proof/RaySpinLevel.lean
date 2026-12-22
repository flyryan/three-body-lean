import RayRowsFinal

/-! Recover the angular vector at infinity using the ideal alone at the anchor. -/
namespace Three.RaySpin
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve ExitColumn RealPhase.Data OpenBarrier LaunchChart SampleMode SampleWindow OpenImpulse OpenBox OpenPortal RayTest RayCenter RaySeed RayRows FlightSpin
variable {m : Data} {v q b w Y : Point} {g d s t δ x y a u c : ℝ} {e n ℓ : V ℝ} {r : Snapshot} {H : Track} {h : Params → Track} {l U : V ℝ} {E : ℝ}

theorem transported (l : r ∈ m.shell E ℓ) (sc : Scales m g d 1)
    (p : Sol m g v b H) (z : ready m r n g d v b H) (j : -3<t) :
    d • Jm m (pos m g v b H t) (TailFlight.vel m g v H t)=m.mass • ℓ := by
  have c := TailFlight.ordinary p sc (one_pow 2)
  have i : (0:ℝ) ∈ times 1 d 1 := by norm_num [times]
  have a : bodies m (run m g v b H 1 d 1 0) ∈ Trace.hull m r :=
    ⟨Trace.valid c.lift _ (Trace.holds i),by
      simpa only [relative_bodies] using z.1⟩
  have h := Trace.persistent m r c.lift i (TailFixed.inside sc j) a
  have q := Sphere.levelSpin (Trace.level l h)
  change Jm m (m.body _).pair (m.body _).pair = _ at q
  rw [body_pair,body_pair,run,TailFixed.clock_change sc,one_mul,one_smul,Jm,Closure.left_scale] at q
  exact q

theorem intercept (l : r ∈ m.shell E ℓ) (sc : Scales m g d 1)
    (p : Sol m g v b H) (z : ready m r n g d v b H) :
    d • Jm m b v = m.mass • ℓ := by
  apply tendsto_nhds_unique_of_eventuallyEq ((FlightSpin.limit p).const_smul d)
    (tendsto_const_nhds (x:=m.mass • ℓ))
  filter_upwards [eventually_gt_atTop (-3:ℝ)] with t j
  exact transported l sc p z j

end
end Three.RaySpin
