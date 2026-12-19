module

public import Tilt.Whole
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! The usual acute or right angle of two unoriented planes. -/
@[expose] public section
noncomputable section
namespace Tilt
open Set Filter Topology
open scoped Matrix Real

def cosine (L N : V ℝ) := |L ⬝ᵥ N| / (len L * len N)
def tilt (L N : V ℝ) := Real.arccos (cosine L N)

variable {L N : V ℝ} {M : System} {I : Set ℝ} {q v : ℝ → Q ℝ} {u θ : ℝ}

theorem cosine_spec (l : L ≠ 0) (n : N ≠ 0) :
    0 ≤ cosine L N ∧ cosine L N ≤ 1 ∧
    (cosine L N)^2 * (L ⬝ᵥ L) * (N ⬝ᵥ N) = (L ⬝ᵥ N)^2 := by
  have a := len_pos l
  have b := len_pos n
  have h := dot_nonneg (L ⨯₃ N)
  rw [cross_dot_cross,dotProduct_comm N L] at h
  unfold cosine
  refine ⟨div_nonneg (abs_nonneg _) (mul_pos a b).le,?_,?_⟩
  · rw [div_le_iff₀ (mul_pos a b),one_mul]
    apply le_of_sq_le_sq _ (mul_pos a b).le
    rw [sq_abs,mul_pow,len_sq,len_sq,sq]
    exact sub_nonneg.mp h
  · rw [div_pow,sq_abs,mul_pow,← len_sq L,← len_sq N]
    field_simp

theorem cos_tilt (l : L ≠ 0) (n : N ≠ 0) : Real.cos (tilt L N) = cosine L N :=
  Real.cos_arccos (le_trans (by norm_num) (cosine_spec l n).1) (cosine_spec l n).2.1

theorem tilt_equation (l : L ≠ 0) (n : N ≠ 0) (a : tilt L N = θ) :
    Inclined (Real.cos θ ^ 2) L N := by
  subst θ
  rw [cos_tilt l n]
  exact (cosine_spec l n).2.2.symm

/-- Physical classification with an actual angle in radians. A single
noncollinear instant and nonzero intrinsic angular momentum are enough.
The same symmetry holds on both sides of any collinear instants in I. -/
theorem Physical.angle (p : Physical M I q v) (hu : u ∈ I)
    (hl : M.angular (q u) (v u) ≠ 0) (hn : plane (q u) ≠ 0)
    (fixed : ∀ t ∈ I, plane (q t) ≠ 0 → tilt (M.angular (q t) (v t)) (plane (q t)) = θ) :
    (θ = 0 ∧ Flat M I q v (M.angular (q u) (v u))) ∨
    (θ = π / 2 ∧ Isosceles M I q v (M.angular (q u) (v u))) := by
  have first := fixed u hu hn
  have c := (cosine_spec hl hn).1
  have r : ∀ t ∈ I, plane (q t) ≠ 0 →
      Inclined (Real.cos θ ^ 2) (M.angular (q u) (v u)) (plane (q t)) := by
    intro t ht h
    have a := fixed t ht h
    rw [p.conserved hu ht] at a
    exact tilt_equation hl h a
  have cs := cos_tilt hl hn
  rw [first] at cs
  rcases p.classification hu hl hn r with ⟨e,h⟩|⟨e,h⟩
  · rw [cs] at e
    have k := (sq_eq_sq₀ c (zero_le_one' ℝ)).mp (e.trans (one_pow _).symm)
    rw [tilt,k,Real.arccos_one] at first
    exact Or.inl ⟨first.symm,h⟩
  · rw [cs] at e
    rw [tilt,sq_eq_zero_iff.mp e,Real.arccos_zero] at first
    exact Or.inr ⟨first.symm,h⟩

end Tilt
