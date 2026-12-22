import FlightSwitchFinal

/-! The symmetry of the outgoing launch persists on the full original interval. -/
namespace Three.FlightThin
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data OpenReading OpenBarrier FlightSwitch OpenEntry Set
variable {m : Data} {v q b x y : Point} {g d s t δ E : ℝ} {ℓ n : V ℝ} {r : Snapshot}
  {H : Track} {h : Params → Track} {p u : ℝ → Triple} {I : Set ℝ}

set_option maxHeartbeats 600000 in
theorem from_entry (e : m.m₁=m.m₃) (w : Window v)
    (o : balance v=0) (l : FlightLevel.projected v b)
    (a : ImpulseSieve.area b v .x ^ 2 = ImpulseSieve.area b v .y ^ 2)
    (k : Scales m g d 1) (f : Sol m g v b H)
    (c : m.CartesianMotion I p u) (i : s∈I)
    (z : run m g v b H 1 d 1 0=relative (p s,u s)) :
    ∃ j : V ℝ, (j=0 ∨ j=pole v) ∧
      ∀ t∈I,TailFixed.keeps (swap v j) (relative (p t,u t)) := by
  obtain ⟨j,y,l₁,l₂⟩ := FlightSwitch.select w o l a
  have r := FlightSwitch.good e v j
  have q := (TailFixed.scaled (v:=v) (b:=b) (H:=H) (t:=0) (T:=swap v j) k).mpr
    (TailFixed.at_time r k f l₁ l₂ (by norm_num))
  rw [mul_zero,z] at q
  exact ⟨j,y,fun _ b₀ => TailFixed.propagate (z:=fun t=>relative (p t,u t)) r c.project i b₀ q⟩

lemma sides_of_fixed {j : V ℝ}
    (h : ∀ t∈I,TailFixed.keeps (swap v j) (relative (p t,u t))) :
    IsoCartesian.pairs .z (Trace.arc I p u) := by
  rintro _ ⟨t,i,rfl⟩
  have z : balance (p t).pair=0 := FlightSwitch.equal (v:=v) (z:=j) (h t i).1
  exact congrArg Real.sqrt (show edgeAt (p t).pair .x ⋆₃ edgeAt (p t).pair .x =
    edgeAt (p t).pair .y ⋆₃ edgeAt (p t).pair .y from sub_eq_zero.mp z)
end
end Three.FlightThin
