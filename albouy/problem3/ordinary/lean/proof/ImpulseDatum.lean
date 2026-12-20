import ImplicitAnalyticFinal

/-! One transverse miss distance and its infinitesimal change. -/
namespace Three.Impulse
noncomputable section
open Polynomial

structure Datum where
  d : ℝ
  h : ℝ
  w : ℝ
  hi : 0 < h
  wi : 0 < w

structure Variation where
  d : ℝ
  h : ℝ
  w : ℝ

def distinct (p q : Datum) : Prop := p.d ≠ q.d ∨ p.h ≠ q.h

def N (p : Datum) : ℝ[X] := (X + C p.d) ^ 2 + C p.h
def D (p : Datum) : ℝ[X] := C 2 * (X + C p.d)
def L (p : Datum) (a : Variation) : ℝ[X] := D p * C a.d + C a.h
def M (p : Datum) (a : Variation) : ℝ[X] :=
  (C a.w * D p + C p.w * (C 2 * C a.d)) * N p - C p.w * D p * L p a

def base (p : Datum) (s : ℝ) : ℝ := (s + p.d)^2 + p.h
def change (p : Datum) (a : Variation) (s : ℝ) : ℝ :=
  ((a.w * (2 * (s + p.d)) + p.w * (2 * a.d)) * base p s -
    p.w * (2 * (s + p.d)) * ((2 * (s + p.d)) * a.d + a.h)) / base p s ^ 2

theorem base_pos (p : Datum) (s : ℝ) : 0 < base p s :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) p.hi

theorem eval_N (p : Datum) (s : ℝ) : eval s (N p) = base p s := by
  simp [N, base]

theorem eval_D (p : Datum) (s : ℝ) : eval s (D p) = 2 * (s + p.d) := by
  simp [D]

theorem eval_M (p : Datum) (a : Variation) (s : ℝ) :
    eval s (M p a) = change p a s * base p s ^ 2 := by
  rw [change, div_mul_cancel₀ _ (pow_ne_zero 2 (base_pos p s).ne')]
  simp only [M, L, eval_add, eval_sub, eval_mul, eval_C, eval_N, eval_D]

theorem degree_N (p : Datum) : (N p).natDegree = 2 := by
  have t : (C p.h).natDegree < ((X + C p.d) ^ 2).natDegree := by
    simp [natDegree_pow]
  rw [N, natDegree_add_eq_left_of_natDegree_lt t, natDegree_pow, natDegree_X_add_C]

theorem monic_N (p : Datum) : (N p).Monic := by
  apply ((monic_X_add_C p.d).pow 2).add_of_left
  apply degree_lt_degree
  simp [natDegree_pow]

theorem prime_N (p : Datum) : Prime (N p) := by
  apply Irreducible.prime
  apply irreducible_of_degree_le_three_of_not_isRoot
  · simp [degree_N]
  · intro x
    rw [IsRoot, eval_N]
    exact (base_pos p x).ne'

end
end Three.Impulse
