module

public import ThreeBody.SpaceFieldSamples

/-! # Generate the real coefficients from initial data by a finite recurrence -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

/-- At step n the entries through n have been filled. Later entries are
never read by the recursion. -/
def seriesStage (M : Masses) (e δ : ℝ) (x : Sphere) : ℕ → ℕ → Sphere
  | 0 => fun _ => x
  | n+1 =>
    let u := seriesStage M e δ x n
    Function.update u (n+1) (((n:ℝ)+1)⁻¹ •
      (((n-1:ℕ):ℝ) • u (n-1) + δ • sampleField M e u n))

def seriesTerm (M : Masses) (e δ : ℝ) (x : Sphere) (n : ℕ) : Sphere :=
  seriesStage M e δ x n n

variable (M : Masses) (e δ : ℝ) (x : Sphere)

lemma seriesStage_prefix (n : ℕ) :
    ∀ k ≤ n, seriesStage M e δ x n k = seriesTerm M e δ x k := by
  induction n with
  | zero =>
    intro k hk
    rw [Nat.eq_zero_of_le_zero hk]
    rfl
  | succ n ih =>
    intro k hk
    rcases eq_or_ne k (n+1) with he|he
    · subst k
      rfl
    simp only [seriesStage, Function.update_of_ne he]
    exact ih k (by omega)

theorem seriesTerm_zero : seriesTerm M e δ x 0 = x := rfl

theorem seriesTerm_rec (n : ℕ) :
    ((n:ℝ)+1) • seriesTerm M e δ x (n+1) =
      ((n-1:ℕ):ℝ) • seriesTerm M e δ x (n-1) + δ • sampleField M e (seriesTerm M e δ x) n := by
  have h := seriesStage_prefix M e δ x n
  change ((n:ℝ)+1) • seriesStage M e δ x (n+1) (n+1) = _
  simp only [seriesStage,Function.update_self]
  rw [smul_inv_smul₀ (by positivity),h _ (Nat.sub_le _ _),sampleField_congr M e h]

lemma seriesTerm_one : seriesTerm M e δ x 1 = δ • sphereField M e x := by
  simpa [seriesTerm_zero,sampleField_zero] using seriesTerm_rec M e δ x 0

theorem seriesTerm_unique {u : ℕ → Sphere} (h₀ : u 0 = x)
    (h : ∀ n : ℕ, ((n:ℝ)+1) • u (n+1) =
      ((n-1:ℕ):ℝ) • u (n-1) + δ • sampleField M e u n) :
    u = seriesTerm M e δ x := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => exact h₀
    | succ n =>
      have hp : ∀ k ≤ n, u k = seriesTerm M e δ x k :=
        fun k hk => ih k (Nat.lt_succ_of_le hk)
      have he := h n
      rw [hp _ (Nat.sub_le _ _),sampleField_congr M e hp,← seriesTerm_rec M e δ x n] at he
      simpa only [inv_smul_smul₀ (by positivity : ((n:ℝ)+1) ≠ 0)] using
        congrArg (((n:ℝ)+1)⁻¹ • ·) he

end ThreeBody.Space
