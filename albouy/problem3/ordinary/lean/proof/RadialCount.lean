import RadialLift

/-! Height plus the number of independent ordinary measurements cannot
exceed the number of variables in a polynomial ring. -/
namespace Three.Radial
noncomputable section
open MvPolynomial Cardinal
variable {σ : Type} [Fintype σ] {P : Ideal (MvPolynomial σ ℝ)}

lemma number {ι : Type} [Fintype ι] {v : ι → MvPolynomial σ ℝ} (a : Free C P v) :
    Fintype.card ι ≤ Fintype.card σ := by
  have k : AlgebraicIndependent ℝ v := by
    apply algebraicIndependent_iff.mpr
    intro p h
    rw [aeval_eq_eval₂Hom] at h
    exact a p (h.symm ▸ P.zero_mem)
  have j := k.cardinalMk_le_trdeg
  rw [MvPolynomial.trdeg_of_isDomain,lift_id,mk_fintype,mk_fintype] at j
  exact Nat.cast_le.mp j

theorem bound (n : ℕ) {ι : Type} [Fintype ι] {v : ι → MvPolynomial σ ℝ}
    (p : P.IsPrime) (a : Free C P v) (w : Fintype.card σ≤Fintype.card ι+n) :
    P.height≤↑n := by
  induction n generalizing ι P with
  | zero =>
    apply Ideal.height_le_iff.mpr
    intro Q q t
    obtain ⟨z,h,k⟩ := Set.exists_of_ssubset (show (Q:Set (MvPolynomial σ ℝ)) ⊂ (P:Set (MvPolynomial σ ℝ)) from t)
    have u := number (Radial.lift q t.le h k a)
    rw [Fintype.card_option] at u
    omega
  | succ n ih =>
    apply Ideal.height_le_iff.mpr
    intro Q q t
    obtain ⟨z,h,k⟩ := Set.exists_of_ssubset (show (Q:Set (MvPolynomial σ ℝ)) ⊂ (P:Set (MvPolynomial σ ℝ)) from t)
    have u := ih q (Radial.lift q t.le h k a) (by rw [Fintype.card_option];omega)
    rw [Nat.cast_succ]
    exact lt_of_le_of_lt u ((ENat.add_one_le_iff (by simp : (n:ℕ∞)≠⊤)).mp le_rfl)

#print axioms bound
end
end Three.Radial
