import RayCycleDiagram

/-! The unit-coupling relative force commutes with the cycle of the bodies. -/
namespace Three.RayCycle
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve ExitColumn RealPhase.Data OpenBarrier LaunchChart SampleMode SampleWindow OpenImpulse OpenBox OpenPortal RayTest RayCenter RealPhase.Data.Restriction CycleMass
variable {m : Data} {v q b w Y : Point} {g d s t δ x y a u c : ℝ} {e n ℓ : V ℝ} {r : Snapshot} {H : Track} {h : Params → Track} {u₀ : Triple} {z : ℝ}

lemma pair (u : Triple) : (CycleMass.body u).pair=CycleTips.move u.pair := by
  apply ExitMirror.edge_ext
  · rw [CycleTips.first]
    funext i
    rw [at_x,at_y]
    rfl
  rw [CycleTips.second,at_z]
  funext i
  simp only [at_x,at_y,Pi.neg_apply,Pi.add_apply,Triple.pair,CycleMass.body,pack,Sum.elim_inr,
    Sum.elim_inl,Pi.sub_apply]
  ring

lemma hom (v : Point) (t : ℝ) :
    CycleTips.move (t • v)=t • CycleTips.move v := by
  apply ExitMirror.edge_ext
  · rw [CycleTips.first,PathForce.edge_smul,PathForce.edge_smul,CycleTips.first]
  rw [CycleTips.second,PathForce.edge_smul,PathForce.edge_smul,CycleTips.second,smul_neg]

lemma force (m : Data) (v : Point) :
    PathForce.A (data m) (CycleTips.move v)=CycleTips.move (PathForce.A m v) := by
  have k:=PathForce.physical (data m) (body (m.body v))
  rw [gravity,pair,PathForce.physical,pair,body_pair,hom] at k
  exact ((smul_right_injective Point m.hG.ne').eq_iff.mp k).symm

lemma cube (v : Point) :
    CycleTips.move (CycleTips.move (CycleTips.move v)) = v := by
  apply ExitMirror.edge_ext
  · rw [CycleTips.first,CycleTips.second,CycleTips.third,neg_neg]
  rw [CycleTips.second,CycleTips.third,CycleTips.first,neg_neg]

end
end Three.RayCycle
