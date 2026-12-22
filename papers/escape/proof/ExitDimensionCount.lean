import ExitDimensionTower

/-! A chain of primes strictly below the arc contributes additional independent elements. -/
namespace Three.ExitDimension
noncomputable section
open Filter Topology MvPolynomial RealPhase RealPhase.Data Cardinal Algebra
variable {ι : Type} {P : Ideal Phase} {a : ι → Phase}


theorem total (n : ℕ) [Fintype ι] (p : P.IsPrime) (h : Three.Radial.Free sc P a)
    (w : 12 ≤ Fintype.card ι + n) : P.height ≤ ↑n := by
  induction n generalizing ι P with
  | zero =>
    apply Ideal.height_le_iff.mpr
    intro Q q t
    obtain ⟨z,e,k⟩ := Set.exists_of_ssubset (show (Q:Set Phase) ⊂ (P:Set Phase) from t)
    have u := bound (Three.Radial.lift q t.le e k h)
    rw [Fintype.card_option] at u
    omega
  | succ n ih =>
    apply Ideal.height_le_iff.mpr
    intro Q q t
    obtain ⟨z,e,k⟩ := Set.exists_of_ssubset (show (Q:Set Phase) ⊂ (P:Set Phase) from t)
    have u := ih q (Three.Radial.lift q t.le e k h) (by rw [Fintype.card_option];omega)
    rw [Nat.cast_succ]
    exact lt_of_le_of_lt u ((ENat.add_one_le_iff (by simp : (n:ℕ∞)≠⊤)).mp le_rfl)

theorem seven {x : ExitSensor.Label → Phase}
    (p : P.IsPrime) (h : Three.Radial.Free sc P x) : P.height ≤ 7 := by
  simpa using total 7 p h (by simp [ExitSensor.Label])

end
end Three.ExitDimension
