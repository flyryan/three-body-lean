import FlightSwitchProjection

/-! A single exchange fixes both asymptotic data. -/
namespace Three.FlightSwitch
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data OpenReading OpenBarrier SpanSpace TwinFlip FlightLevel
variable {m : Data} {v q b x y : Point} {g d s t δ E : ℝ} {ℓ n : V ℝ} {r : Snapshot}
  {H : Track} {h : Params → Track} {u z : V ℝ} {ε : ℝ} {i : Edge}

theorem select (w : Window v) (o : balance v=0) (p : FlightLevel.projected v b)
    (a : ImpulseSieve.area b v .x ^ 2 = ImpulseSieve.area b v .y ^ 2) :
    ∃ z : V ℝ, (z=0 ∨ z=pole v) ∧ swap v z v=v ∧ swap v z b=b := by
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ a with h|h
  · refine ⟨0,Or.inl rfl,?_,fixed w o p (none v) (by rw [one_mul,h]) (by rw [one_mul,h])⟩
    rw [swap,LinearMap.comp_apply,fixes o,(none v).1]
  refine ⟨pole v,Or.inr rfl,?_,fixed w o p (negative w) (by rw [neg_one_mul,h])
    (by rw [neg_one_mul,h,neg_neg])⟩
  rw [swap,LinearMap.comp_apply,fixes o,ExitNormal.fixed]
end
end Three.FlightSwitch
