import CombineShiftsRank

/-! The two physical scales preserve rank in the Cartesian coordinates used by the shell theorem. -/
namespace Three.CombineShifts
noncomputable section
open RealPhase TailFlight TailPair LaunchChart EndJump EndLoop FreeTangent Filter Topology
variable {m : Data} {k d ν : ℝ} {x v z : State}


def encode (d ν : ℝ) : State →L[ℝ] Patch.W :=
  LinearMap.toContinuousLinearMap {
    toFun := fun y : State => Sum.elim (ν • y.2) (d • y.1)
    map_add' := by
      intro a b
      funext i
      cases i <;> simp [smul_add]
    map_smul' := by
      intro t a
      funext i
      cases i <;> simp [smul_smul,mul_assoc,mul_left_comm]
  }

theorem encode_launch (m : Data) (d ν : ℝ) (x : State) :
    cartVars (launch m d ν x) = encode d ν x := by
  simp only [launch,bodies,stretch,cartVars,m.body_pair]
  rfl

theorem encode_inj (e : Scales m k d ν) : Function.Injective (encode d ν) := by
  intro a b w
  apply Prod.ext
  · funext i
    exact mul_left_cancel₀ e.distance.ne' (show d * a.1 i = d * b.1 i from congrFun w (.inr i))
  · funext i
    exact mul_left_cancel₀ e.speed.ne' (show ν * a.2 i = ν * b.2 i from congrFun w (.inl i))

theorem Disk.family {B : Mat} (u : Disk m k x B) (j : Function.Injective B)
    (e : Scales m k d ν) :
    Patch.family (EndShift.reachable m (launch m d ν x)) := by
  obtain ⟨f,a,_,b,r⟩ := u
  refine ⟨encode d ν ∘ f,(encode d ν).comp B,0,?_,(encode_inj e).comp j,?_⟩
  · rw [← b.fderiv]
    exact (encode d ν).hasStrictFDerivAt.comp 0 a.hasStrictFDerivAt
  filter_upwards [r] with w h
  exact ⟨_,h d ν e,encode_launch m d ν (f w)⟩

end
end Three.CombineShifts
