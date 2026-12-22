import OpenBarrierFinal

/-! Use the inverted launch coefficients in the original physical units. -/
namespace Three.OpenLock
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data RealPhase.Data.Frame PlaneGap OpenReading OpenBarrier LaunchChart SampleMode SampleWindow OpenImpulse OpenBox OpenPortal
variable {v q b : Point} {m : Data} {n ℓ : V ℝ} {E g d s t : ℝ} {r : Snapshot}
  {H : Track} {I : Set ℝ} {z : ℝ → State} {p u : ℝ → Triple} {x w : Point} {Q Z : ℝ → Point}


theorem restore (w : Window v) (a : Portal m 1 (x,v)) :
    ∀ᶠ u in 𝓝 ((0,x,v):Bundle), Window (a.W u).2 ∧
      ∃ b H, Sol m u.1 (a.W u).2 b H ∧ entry m u.1 (a.W u).2 b H 1 = u.2 := by
  have k : Tendsto (fun u => (a.W u).2) (𝓝 ((0,x,v):Bundle)) (𝓝 v) := by
    simpa only [a.W0] using a.anaW.continuousAt.snd.tendsto
  filter_upwards [k.eventually w.near,a.points] with z h p
  obtain ⟨⟨H,r,e⟩,j⟩ := p
  refine ⟨h,base 1 (a.W z),H,?_,?_⟩
  · simpa only [top,one_smul] using r
  have f := entry_eq (one_pow 2) m z.1 (a.W z) H
  rw [e] at f
  simpa only [top,one_smul] using f.trans j

theorem units (sc : Scales m g d 1) (t₀ : 0<t) : Scales m (g*t) (d*t⁻¹) 1 := by
  refine ⟨mul_pos sc.distance (inv_pos.mpr t₀),one_pos,?_⟩
  rw [sc.coupling]
  field_simp

lemma chosen_entry (h : entry m g v b H 1 = (x,w))
    (k : chosen (Trace.ideal m r) n (d • x) w) :
    chosen (Trace.ideal m r) n (run m g v b H 1 d 1 0).1 (run m g v b H 1 d 1 0).2 := by
  simpa only [initial,h,TailPair.stretch,one_smul] using k

end
end Three.OpenLock
