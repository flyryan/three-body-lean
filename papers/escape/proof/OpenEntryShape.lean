import OpenTransferFinal

/-! The relevant planar or spatial condition holds at every sufficiently late date. -/
namespace Three.OpenEntry
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data RealPhase.Data.Frame PlaneGap OpenReading OpenBarrier LaunchChart SampleMode SampleWindow OpenImpulse OpenBox OpenPortal ExitNormal ExitFamily ExitEntry
variable {v q b : Point} {m : Data} {n ℓ : V ℝ} {E g d s t : ℝ} {r : Snapshot}
  {H : Track} {I : Set ℝ} {z : ℝ → State} {p u : ℝ → Triple} {x w : Point} {Q Z : ℝ → Point} {h : Params → Track} {δ : ℝ}


def Geometry (n : V ℝ) (r : Snapshot) : Prop :=
  if n=0 then ExitSpatial.outside r else inPlane n r

theorem geometry (c : m.CartesianMotion I p u) (i : s∈I) (k : t∈I)
    (f : Geometry n (p s,u s)) : Geometry n (p t,u t) := by
  unfold Geometry at f ⊢
  by_cases j : n=0
  · rw [ite_eq_left j] at f ⊢
    exact ExitSpatial.stays c i k f
  rw [ite_eq_right j] at f ⊢
  exact Trace.keep_plane (Trace.valid c _ (Trace.holds i)) f _ (Trace.contains_arc c i (Trace.holds k))

theorem admissible (c : m.CartesianMotion I p u) (i : s∈I)
    (j : ∀ᶠ t in atTop, t∈I) (f : Geometry n (p s,u s)) (w : Window v)
    (l : Tendsto (fun t => (u t).pair) atTop (𝓝 v)) :
    ∀ᶠ t in atTop, chosen (Trace.ideal m (p s,u s)) n (p t).pair (u t).pair := by
  filter_upwards [j,l.eventually w.near] with t k a
  refine ⟨⟨c.project.ok _ k,(Trace.contains_arc c i (Trace.holds k)).2⟩,?_⟩
  have z := geometry c i k f
  unfold Geometry at z
  split at z
  · rename_i h
    subst n
    exact (spatial_iff a.area).mpr fun d h e => z d h ((ExitNormal.actual (r:=(p t,u t)) h).mp e)
  · rename_i h
    exact (SampleMode.planar h).mpr ((ExitNormal.actual (r:=(p t,u t)) h).mpr z)

end
end Three.OpenEntry
