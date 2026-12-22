import OpenLockRestore

/-! The terminal speed balance holds for every accepted family, regardless of its regularity. -/
namespace Three.OpenLock
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data RealPhase.Data.Frame PlaneGap OpenReading OpenBarrier LaunchChart SampleMode SampleWindow OpenImpulse OpenBox OpenPortal
variable {v q b : Point} {m : Data} {n ℓ : V ℝ} {E g d s t : ℝ} {r : Snapshot}
  {H : Track} {I : Set ℝ} {z : ℝ → State} {p u : ℝ → Triple} {x w : Point} {Q Z : ℝ → Point}


theorem trials (h : Thin m r E ℓ n) (sc : Scales m g d 1) (w : Window v)
    (e : Ahead v (ExitLine.line s v q)) (a : Portal m 1 (ExitLine.line s v q,v))
    (u : ∀ᶠ t in towards,
      accepted (Trace.ideal m r) n d v q (U m v g) s t (Q t) (Z t)) :
    ∀ᶠ t in towards, balance (a.W (test m g v Q Z t)).2 = 0 := by
  have l := OpenBox.launch u w.apart e
  filter_upwards [l.eventually (restore w a),u,self_mem_nhdsWithin] with t f k j
  obtain ⟨p,b,H,y,i⟩ := f
  have c := k.1
  rw [← mul_smul] at c
  exact h.launch (units sc j) y p (chosen_entry i c)

theorem lock (h : Thin m r E ℓ n) (sc : Scales m g d 1) (w : Window v)
    (eq : balance v = 0) (q : Point) : OpenEquation.lock (Trace.ideal m r) n m g d v q := by
  filter_upwards [OpenRay.late w.apart q] with s e
  intro a Q Z z
  rw [eq]
  exact trials h sc w e a z

end
end Three.OpenLock
