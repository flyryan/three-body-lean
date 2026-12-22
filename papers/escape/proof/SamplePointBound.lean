import SampleCriticalFinal

/-! A compact box depending only on a witness contains the whole relevant sublevel. -/
namespace Three.SamplePoint
noncomputable section
open MvPolynomial Filter Topology Set SampleCritical SampleSwap
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι]


omit [Fintype ι] in
lemma polynomial (φ : R →+* ℝ) (f : MvPolynomial ι R) :
    Continuous (fun x : ι → ℝ => eval₂Hom φ x f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [eval₂Hom_C]; exact continuous_const
  | add _ _ u v => simp only [map_add]; exact u.add v
  | mul_X _ i h => simp only [map_mul,eval₂Hom_X']; exact h.mul (continuous_apply i)

theorem smooth_cost (φ : R →+* ℝ) (f : MvPolynomial ι R) (d : ℕ) (L : ℝ) :
    Continuous (cost φ f d L) := by
  unfold cost weight
  refine (continuous_const.mul ((polynomial φ f).pow 2)).add ?_
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).pow _

lemma nonneg (x : ι → ℝ) (d : ℕ) : 0 ≤ weight d x :=
  Finset.sum_nonneg fun i _ => by rw [pow_mul']; exact sq_nonneg _

def cube (u : ι → ℝ) (d : ℕ) :=
  Icc (fun _ : ι => -(1+weight d u)) (fun _ => 1+weight d u)

lemma inside {φ : R →+* ℝ} {f : MvPolynomial ι R} {d : ℕ} {L : ℝ}
    (hd : 0 < d) (hL : 0 ≤ L) {x u : ι → ℝ} (e : eval₂Hom φ u f = 0)
    (h : cost φ f d L x ≤ cost φ f d L u) : x ∈ cube u d := by
  simp only [cost,e,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_add] at h
  have b : weight d x ≤ weight d u := by
    exact (le_add_of_nonneg_left (by positivity)).trans h
  have y (i : ι) : |x i| ≤ 1+weight d u := by
    rcases le_total |x i| 1 with k|k
    · exact k.trans (le_add_of_nonneg_right (nonneg u d))
    have w : |x i| ≤ |x i| ^ (2*d) := by
      simpa only [pow_one] using pow_le_pow_right₀ k (by omega : 1 ≤ 2*d)
    have t : x i ^ (2*d) ≤ weight d x :=
      Finset.single_le_sum (f:=fun j => x j ^ (2*d))
        (fun j _ => by rw [pow_mul']; exact sq_nonneg _) (Finset.mem_univ i)
    rw [(even_two.mul_right d).pow_abs] at w
    exact w.trans (t.trans (b.trans (le_add_of_nonneg_left zero_le_one)))
  exact ⟨fun i => (abs_le.mp (y i)).1,fun i => (abs_le.mp (y i)).2⟩

end
end Three.SamplePoint
