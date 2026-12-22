import OrbitTestPowers

/-! A finite test using at most degree many derivatives. -/
namespace Three.OrbitTest
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.FullNormal _root_.Three.AxesPlane RealPhase.Fibre RealPhase.Data.Frame MvPolynomial
variable {E : Type} [Field E] {m : Data} {S : Set Snapshot} {h : ℝ} {ℓ : V ℝ}
  {φ : Phase →+* E} {ψ : R →+* E} {p f : R} {D : R → R}


lemma degree_bound [CharZero E] (d : Law D) (z : ∀ q : R, ψ q=0 ↔ p∣q)
    (a : ψ (D p)≠0) (b : f≠0) (n : ℕ) (x : f.totalDegree<p.totalDegree*(n+1)) :
    ∃ j : ℕ, j≤n ∧ ψ (D^[j] f)≠0 := by
  by_contra! c
  obtain ⟨g,h⟩ := multiplicity d z a n c
  have p₀ : p≠0 := fun e => a (by rw [e,d.zero,map_zero])
  have g₀ : g≠0 := fun e => b (by rw [h,e,mul_zero])
  rw [h,totalDegree_mul_of_isDomain (pow_ne_zero _ p₀) g₀,exact_pow p₀] at x
  exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) x

theorem finite [CharZero E] (d : Law D) (z : ∀ q : R, ψ q=0 ↔ p∣q)
    (a : ψ (D p)≠0) (h₀ : ∀ t : ℝ, D (MvPolynomial.C t)=0) (b : f≠0) :
    ∃ j : ℕ, j≤f.totalDegree ∧ ψ (D^[j] f)≠0 := by
  have e : 1≤p.totalDegree := by
    by_contra! i
    have k := totalDegree_eq_zero_iff_eq_C.mp (show p.totalDegree=0 by omega)
    exact a (by rw [k,h₀,map_zero])
  apply degree_bound d z a b
  exact lt_of_lt_of_le (Nat.lt_succ_self _)
    (by simpa only [one_mul] using Nat.mul_le_mul_right (f.totalDegree+1) e)

end
end Three.OrbitTest
