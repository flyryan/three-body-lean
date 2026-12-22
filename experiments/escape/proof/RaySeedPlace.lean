import RayLaunchFinal

/-! At the original launch, spatiality makes no demand on velocity rank alone. -/
namespace Three.RaySeed
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve ExitColumn RealPhase.Data OpenBarrier LaunchChart SampleMode SampleWindow OpenImpulse OpenBox OpenPortal RayTest RayCenter ExitNormal OpenEntry
variable {m : Data} {v q b w Y : Point} {g d s t δ x y a u c : ℝ} {e n ℓ : V ℝ} {r : Snapshot} {H : Track} {h : Params → Track} {z z' : State} {E : ℝ}

def place (n : V ℝ) (z : State) : Prop :=
  if n=0 then ∀ k : V ℝ, k≠0 → ¬lies k z else lies n z

lemma physical (n : V ℝ) (r : Snapshot) :
    place n (relative r) ↔ Geometry n r := by
  unfold place Geometry
  by_cases j : n=0
  · rw [ite_eq_left j,ite_eq_left j]
    exact ⟨fun h k l p => h k l ((actual l).mpr p),fun h k l p=>h k l ((actual l).mp p)⟩
  rw [ite_eq_right j,ite_eq_right j,actual j]

lemma of_mode (u : mode n z.1 z.2) : place n z := by
  unfold place
  split
  · rename_i j
    subst n
    exact SampleMode.spatial u
  · rename_i j
    exact (SampleMode.planar j).mp u

lemma transfer (k : place n z) (a : pole z'.2 ≠ 0)
    (e : ∀ w : V ℝ, w≠0 → (lies w z' ↔ lies w z)) : mode n z'.1 z'.2 := by
  unfold place at k
  split at k
  · rename_i j
    subst n
    exact (spatial_iff a).mpr fun w t h => k w t ((e w t).mp h)
  · rename_i j
    exact (SampleMode.planar j).mpr ((e n j).mpr k)

end
end Three.RaySeed
