import OpenPlanesTransform

/-! The change of intercept preserves the entire set of possible plane normals. -/
namespace Three.OpenPlanes
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data RealPhase.Data.Frame PlaneGap OpenReading OpenBarrier LaunchChart SampleMode SampleWindow OpenImpulse OpenBox OpenPortal ExitNormal ExitFamily
variable {v q b : Point} {m : Data} {n ℓ : V ℝ} {E g d s t : ℝ} {r : Snapshot}
  {H : Track} {I : Set ℝ} {z : ℝ → State} {p u : ℝ → Triple} {x w : Point} {Q Z : ℝ → Point} {h : Params → Track} {δ : ℝ}


lemma shift (m : Data) (e : t≠0) (v b : Point) (δ : ℝ) (n : V ℝ) :
    (ExitMirror.turn n v=v ∧ ExitMirror.turn n (offset m v δ+t • b)=offset m v δ+t • b) ↔
    ExitMirror.turn n v=v ∧ ExitMirror.turn n b=b := by
  apply and_congr_right
  intro k
  rw [offset,map_add,map_smul,map_smul,ExitMirror.force,k,add_right_inj]
  exact (smul_right_injective Point e).eq_iff

theorem same (sc : Scales m g d 1) (p : Sol m g v b H) (e : 0<t)
    (f : Sol m (g*t) v (offset m v δ+t • b) (family h g v b (offset m v δ) t))
    (u : 1<s) (j : n≠0) :
    lies n (ExitClock.scaled m g v b (offset m v δ) h d s t) ↔
      lies n (run m g v b H 1 d 1 0) := by
  have w := OpenLock.units sc e
  have k := TailFlight.ordinary f w (one_pow 2)
  have o : (0:ℝ) ∈ times 1 (d*t⁻¹) 1 := by norm_num [times]
  have l := time sc.distance e u
  rw [←read sc.distance e]
  exact (Iff.intro (propagate k l o j) (propagate k o l j)).trans
    ((ExitNormal.launch f w j).trans ((shift m e.ne' v b δ n).trans
      (ExitNormal.launch p sc j).symm))

end
end Three.OpenPlanes
