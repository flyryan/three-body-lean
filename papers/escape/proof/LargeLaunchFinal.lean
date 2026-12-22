import LargeLaunchFamily

/-! Infinite rational launch classes with a single threshold for all degrees and rates. -/
namespace Three.LargeLaunch
noncomputable section
open RealPhase TailFlight LaunchChart ImpulseBridge FreeRank WeakRank Filter Topology
variable {m : Data} {q v : Point} {p : State} {d ν u : ℝ}


theorem rational_family (m : Data) (a : ℚ) (h : 6/7 ≤ a) :
    ∀ᶠ n : ℕ in atTop,
      RationalPoint (band a).1 ∧ RationalPoint ((n:ℝ) • (band a).2) ∧
      Conclusion m (launch m 1 n (band a)) := by
  have e : Eligible m (band a) := ImpulseSpan.eligible m (by
    have e : (((6/7:ℚ):ℝ)) ≤ (a:ℝ) := by exact_mod_cast h
    norm_num at e
    exact e)
  exact (integers e (rational_band a).2).mono fun _ b => ⟨(rational_band a).1,b⟩

theorem both (m : Data) :
    ∀ᶠ n : ℕ in atTop,
      Conclusion m (launch m 1 n (band 1)) ∧ Conclusion m (launch m 1 n (band 2)) := by
  have a := (ImpulseSpan.both m).1
  have b := (ImpulseSpan.both m).2
  have u : ∀ᶠ ν in atTop, Full m (launch m 1 ν (band 1)) := WeakRank.fast a one_pos
  have v : ∀ᶠ ν in atTop, Full m (launch m 1 ν (band 2)) := WeakRank.fast b one_pos
  exact (tendsto_natCast_atTop_atTop.eventually (u.and v)).mono
    fun _ e => ⟨e.1.conclusion,e.2.conclusion⟩

theorem two_mass_lists (m₁ m₂ : Data) :
    ∀ᶠ n : ℕ in atTop,
      Conclusion m₁ (launch m₁ 1 n (band 1)) ∧ Conclusion m₂ (launch m₂ 1 n (band 2)) :=
  ((both m₁).and (both m₂)).mono fun _ e => ⟨e.1.1,e.2.2⟩

end
end Three.LargeLaunch
