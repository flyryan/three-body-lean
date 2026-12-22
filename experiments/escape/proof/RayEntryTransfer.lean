import RayStrictFinal

/-! A sufficiently late ordinary state has a launch chart in the open region of the original velocity. -/
namespace Three.RayEntry
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve ExitColumn RealPhase.Data OpenBarrier LaunchChart SampleMode SampleWindow OpenImpulse OpenBox OpenPortal RayTest RayCenter OpenEntry ExitEntry RayRegion RaySeed RealPhase.Data.Restriction RealPhase.Data.Frame
variable {m : Data} {v q b w Y : Point} {g d s t δ x y a u c : ℝ} {e n ℓ : V ℝ} {r : Snapshot} {H : Track} {h : Params → Track} {E : ℝ} {I : Set ℝ} {p l : ℝ → Triple} {z : ℝ → State}

def Realizes (m : Data) (x : State) :=
  ∃ a b g d H, Area m a ∧ Scales m g d 1 ∧ Sol m g a b H ∧ run m g a b H 1 d 1 0=x

theorem fits (m : Data) (w : Ordered v e x y) (h₀ : Irregular m x y) (l : ExitSpeed.flight v z)
    (y : Tendsto (fun t=>(z t).2) atTop (𝓝 v)) :
    ∀ᶠ t in atTop, Realizes m (z t) := by
  have e : TailChart.Free (top 1 (point v)) (base 1 (point v)) := by
    simpa [point,base,top] using free_zero w.apart
  obtain ⟨a⟩ := OpenPortal.right_inverse m e
  have h := (normalize_limit m l y).eventually (RayTrial.restore (RayRegion.near w h₀) a)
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
end Three.RayEntry
