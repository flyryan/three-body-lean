import OpenEntryShape

/-! Restore one exact Newtonian continuation with an outgoing velocity near the original one. -/
namespace Three.OpenEntry
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data RealPhase.Data.Frame PlaneGap OpenReading OpenBarrier LaunchChart SampleMode SampleWindow OpenImpulse OpenBox OpenPortal ExitNormal ExitEntry
variable {v q b : Point} {m : Data} {n ℓ : V ℝ} {E g d s t : ℝ} {r : Snapshot}
  {H : Track} {I : Set ℝ} {z : ℝ → State} {p u : ℝ → Triple} {x w : Point} {Q Z : ℝ → Point} {h : Params → Track} {δ : ℝ}


def Fits (m : Data) (x : State) :=
  ∃ a b g d H, Window a ∧ Scales m g d 1 ∧ Sol m g a b H ∧ run m g a b H 1 d 1 0=x

theorem fits (m : Data) (w : Window v) (l : ExitSpeed.flight v z)
    (y : Tendsto (fun t=>(z t).2) atTop (𝓝 v)) :
    ∀ᶠ t in atTop, Fits m (z t) := by
  have e : TailChart.Free (top 1 (point v)) (base 1 (point v)) := by
    simpa [point,base,top] using free_zero w.apart
  obtain ⟨a⟩ := OpenPortal.right_inverse m e
  have h := (normalize_limit m l y).eventually (OpenLock.restore w a)
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with t hv k
  obtain ⟨u,b,H,r,o⟩ := hv
  let ρ := (4:ℝ)*t⁻¹
  have p : 0 < ρ := by unfold ρ; positivity
  refine ⟨_,b,m.G*ρ,ρ⁻¹,H,u,⟨inv_pos.mpr p,one_pos,?_⟩,r,?_⟩
  · rw [one_pow,mul_one,mul_assoc,mul_inv_cancel₀ p.ne',mul_one]
  rw [initial]
  refine (congrArg (TailPair.stretch ρ⁻¹ 1) o).trans ?_
  change TailPair.stretch ρ⁻¹ 1 (ρ • (z t).1,(z t).2) = z t
  simp only [TailPair.stretch,inv_smul_smul₀ p.ne',one_smul,Prod.mk.eta]

end
end Three.OpenEntry
