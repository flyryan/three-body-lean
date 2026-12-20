import OffsetRankRows

/-! The integer inequalities force independence for every real matrix in the box. -/
namespace Three.OffsetRank
noncomputable section
open Finset
variable {X : Fin 8 → Fin 8 → ℝ} {P B L H : Fin 8 → Fin 8 → ℤ} {i k : Fin 8}

theorem certify (b : bounds L H P) (t : test P B) (h : boxes L H X) :
    LinearIndependent ℝ X := by
  apply Fintype.linearIndependent_iff.mpr
  intro u v
  obtain ⟨k,_,w⟩ := Finset.exists_max_image Finset.univ (fun i => |u i|) Finset.univ_nonempty
  have a : |u k| * ((unit:ℝ)*(unit:ℝ)) ≤
      ∑ _i : Fin 8, |u k| * ((unit:ℝ)*(unit:ℝ)/16) :=
    le_trans (deviation v B k) (Finset.sum_le_sum fun i _ =>
      mul_le_mul (w i (Finset.mem_univ _)) (small b h t i k) (abs_nonneg _) (abs_nonneg _))
  have d : 0 < (unit:ℝ)*(unit:ℝ) := by unfold unit; positivity
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at a
  have e : |u k| ≤ 0 := le_of_mul_le_mul_right (by rw [zero_mul]; linarith) d
  intro i
  exact abs_nonpos_iff.mp ((w i (Finset.mem_univ _)).trans e)

lemma inhabited (d : ∀ i j, L i j ≤ H i j) : ∃ X, boxes L H X := by
  have a : 0 < (scale:ℝ) := by unfold scale unit ratio; positivity
  refine ⟨fun i j => (L i j:ℝ)/(scale:ℝ), fun i j => ?_⟩
  rw [mul_div_cancel₀ _ a.ne']
  exact ⟨le_rfl,by exact_mod_cast d i j⟩

lemma eight (f : Fin 8 → ℤ) : ∑ j, f j =
    f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + f 7)))))) := by
  simp [Fin.sum_univ_succ]

end
end Three.OffsetRank
