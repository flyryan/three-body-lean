import FlightThinExtend

/-! A proper hull forces persistent equality of the two sides. -/
namespace Three.FlightThin
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data OpenReading OpenBarrier FlightSwitch OpenEntry Set
variable {m : Data} {v q b x y : Point} {g d s t δ E : ℝ} {ℓ n : V ℝ} {r : Snapshot}
  {H : Track} {h : Params → Track} {p u : ℝ → Triple} {I : Set ℝ}

theorem exchange (e : m.m₁=m.m₃)
    (o : TwinLimit.obstruction m) (a : FlightTest.obstruction m)
    (c : m.CartesianMotion I p u) (i : s∈I)
    (j : ∀ᶠ t in atTop,t∈I) (y : Geometry n (p s,u s)) (w : Window v)
    (l : Tendsto (fun t => t⁻¹ • (p t).pair) atTop (𝓝 v))
    (k : Thin m (p s,u s) E ℓ n) :
    ∃ v' z, Window v' ∧ balance v'=0 ∧ (z=0 ∨ z=pole v') ∧
      ∀ t∈I,TailFixed.keeps (swap v' z) (relative (p t,u t)) := by
  have h := ExitSpeed.velocity c.project j w.apart l
  obtain ⟨t,it,f,b₀⟩ := (j.and ((admissible c i j y w h).and
    (fits m w (z:=fun t=>relative (p t,u t)) l h))).exists
  obtain ⟨v',b,g,d,H,w',sc,p₀,k₀⟩ := b₀
  have g₀ : OpenTransfer.seed m (p s,u s) n g d v' b H := by
    rw [OpenTransfer.seed,k₀]
    exact f
  have d₀ := k.launch sc p₀ w' g₀
  obtain ⟨z,u₀,t₀⟩ := from_entry e w' d₀ (TwinLimit.intercept e o k sc p₀ w' g₀)
    (FlightTest.heights e o a k sc p₀ w' g₀) sc p₀ c it k₀
  exact ⟨v',z,w',d₀,u₀,t₀⟩

theorem sides (e : m.m₁=m.m₃) (o : TwinLimit.obstruction m) (a : FlightTest.obstruction m)
    (c : m.CartesianMotion I p u) (i : s∈I)
    (j : ∀ᶠ t in atTop,t∈I) (y : Geometry n (p s,u s)) (w : Window v)
    (l : Tendsto (fun t => t⁻¹ • (p t).pair) atTop (𝓝 v))
    (k : Thin m (p s,u s) E ℓ n) :
    IsoCartesian.pairs .z (Trace.arc I p u) := by
  obtain ⟨_,_,_,_,_,t₀⟩ := exchange e o a c i j y w l k
  exact sides_of_fixed t₀
end
end Three.FlightThin
