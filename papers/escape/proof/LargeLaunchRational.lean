import LargeLaunchScale

/-! Dense rational choices with entire integer tails. Rationality refers to the six relative coordinates. -/
namespace Three.LargeLaunch
noncomputable section
open RealPhase TailFlight LaunchChart ImpulseBridge FreeRank WeakRank Filter Topology
variable {m : Data} {q v : Point} {p : State} {d ν u : ℝ}


theorem rational_mul (h : RationalPoint v) (n : ℕ) : RationalPoint ((n:ℝ) • v) := by
  obtain ⟨w,a⟩ := h
  refine ⟨fun i => (n:ℚ) * w i,fun i => ?_⟩
  simp [a]

theorem integers (g : Eligible m p) (h : RationalPoint p.2) :
    ∀ᶠ n : ℕ in atTop, RationalPoint ((n:ℝ) • p.2) ∧ Conclusion m (launch m 1 n p) :=
  (tendsto_natCast_atTop_atTop.eventually (WeakRank.fast g one_pos)).mono
    fun n a => ⟨rational_mul h n,a.conclusion⟩

theorem rational_directions (h : Apart q) :
    Dense {v : Point | RationalPoint v ∧ ∀ m : Data, Beyond m (q,v) ∧
      ∀ᶠ n : ℕ in atTop, RationalPoint ((n:ℝ) • v) ∧ Conclusion m (launch m 1 n (q,v))} := by
  refine (FreeRank.rational_directions h).mono ?_
  intro v a
  exact ⟨a.1,fun m => ⟨beyond (a.2 m),integers (a.2 m) a.1⟩⟩

theorem rational_positions (h : ImpulseSieve.pole v ≠ 0)
    (e : ∀ i j, i ≠ j → ImpulseSieve.speed v i ≠ ImpulseSieve.speed v j) :
    Dense {q : Point | RationalPoint q ∧ ∀ m : Data, Beyond m (q,v) ∧
      ∀ᶠ n : ℕ in atTop, RationalPoint ((n:ℝ) • q) ∧ Conclusion m (launch m n 1 (q,v))} := by
  refine (FreeRank.rational_positions h e).mono ?_
  intro q a
  refine ⟨a.1,fun m => ⟨beyond (a.2 m),?_⟩⟩
  exact (tendsto_natCast_atTop_atTop.eventually (WeakRank.large (a.2 m) one_pos)).mono
    fun n b => ⟨rational_mul a.1 n,b.conclusion⟩

end
end Three.LargeLaunch
