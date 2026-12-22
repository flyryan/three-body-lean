import JetPathFinite

/-! A local Lipschitz constant for a linear system with coefficients continuous in time. -/
namespace Three.JetPath
noncomputable section
open Set Filter Topology
variable {A : Type} [CommRing A] {D : A → A} {f : A} {n : ℕ} {I : Set ℝ} {s t : ℝ} {z : ℝ → A →+* ℝ}

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Fin n → Fin n → ℝ
def act (b : Mat n) (v : Vec n) : Vec n := fun i => ∑ j, b i j * v j

lemma estimate (b : Mat n) (v w : Vec n) :
    ‖act b v - act b w‖ ≤ (n:ℝ) * ‖b‖ * ‖v-w‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  simp only [Pi.sub_apply, act, ← Finset.sum_sub_distrib, ← mul_sub]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin n, ‖b‖ * ‖v-w‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_mul ((norm_le_pi_norm (b i) j).trans (norm_le_pi_norm b i))
        (norm_le_pi_norm (v-w) j) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_assoc]

lemma bound {b : ℝ → Mat n} (u : ContinuousAt b s) :
    ∃ K : NNReal, ∀ᶠ r in 𝓝 s, LipschitzOnWith K (act (b r)) univ := by
  let k := (n:ℝ) * (‖b s‖+1)
  have h : 0 ≤ k := by unfold k; positivity
  refine ⟨⟨k,h⟩,?_⟩
  filter_upwards [u.norm.eventually (gt_mem_nhds (by linarith : ‖b s‖ < ‖b s‖+1))] with r t
  apply LipschitzWith.lipschitzOnWith
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro x y
  exact (estimate _ _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left t.le (Nat.cast_nonneg n)) (norm_nonneg _))

end
end Three.JetPath
