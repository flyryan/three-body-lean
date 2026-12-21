module

public import LineMarks.Tops

@[expose] public section
namespace LineMarks
noncomputable section
open LineRadial LineVary LineBuild LineGrain LineScale LineDigits Finset
variable {K : Type} [Field K] [CharZero K]
variable {I : Type} [Fintype I] {d : Table I K} {p : Params K}

open Polynomial

omit [CharZero K] in
theorem baseDegree {n : ℕ} {m : ℤ} {f : Biv K} (h : Cap m f)
    (l : m < 2 * ((n:ℤ)+1)) : f.natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i e
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  rw [h i j (by omega),coeff_zero]

def pole (f : Biv K) (r : K) := eval (C r) f

omit [CharZero K] in
lemma vertical_coeff {m : ℤ} {f : Biv K} (h : Cap m f) (r : K) (j n : ℕ)
    (l : m < 2*(n:ℤ)) (hn : 0<n) :
    (pole f r).coeff j = ∑ i ∈ range n,(f.coeff i).coeff j * r^i := by
  have a : f.natDegree < n := by
    exact (baseDegree (n:=n-1) h (by omega)).trans_lt (by omega)
  rw [pole,eval_eq_sum_range' a,finsetSum_coeff]
  refine sum_congr rfl fun i _=>?_
  rw [←map_pow,coeff_mul_C]

theorem edge (h : Data p d) (r : K) (j : ℕ) :
    let f := screen d (7+2*j)
    (pole f r).natDegree≤j ∧
      (pole f r).coeff j = (f.coeff 0).coeff j +
        multiplier K (j+2) 2 * (r * evenMoment d 2) := by
  have g:=degrees d (7+2*j)
  dsimp only
  constructor
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k t
    rw [vertical_coeff g r k (j+2) (by omega) (by omega)]
    apply sum_eq_zero
    intro i _
    rcases i.eq_zero_or_pos with a|a
    · subst i
      by_cases b : k=j+1
      · subst k
        rw [show 7+2*j=5+2*(j+1) by omega,lower h,zero_mul]
      rw [g _ _ (by omega),zero_mul]
    rw [g _ _ (by omega),zero_mul]
  · rw [vertical_coeff g r j (j+2) (by omega) (by omega),add_comm j 2,sum_range_add,
      sum_range_succ,sum_range_succ,sum_range_zero,zero_add,pow_zero,mul_one,pow_one,
      slope]
    have v : ∑ i ∈ range j, ((screen d (7+2*j)).coeff (2+i)).coeff j * r^(2+i) = 0 := by
      apply sum_eq_zero
      intro i _
      rw [g _ _ (by omega),zero_mul]
    rw [v,add_comm 2 j]
    ring1

lemma sixth (i : I) (h : Data p d) (r : K) :
    pole (screen d 6) r = C (low6 p) := by
  have g := degrees d 6
  rw [pole,eval_eq_sum_range' (show (screen d 6).natDegree<1 from
    (baseDegree (n:=0) g (by decide)).trans_lt (by decide)),sum_range_one,pow_zero,mul_one]
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  rcases j.eq_zero_or_pos with a|a
  · subst j
    rw [coeff_C_zero]
    exact six i h
  rw [g _ _ (by omega),coeff_C]
  split <;> first | rfl | omega

lemma eighth (i : I) (h : Data p d) (r : K) :
    pole (screen d 8) r =
    C (low8 p+((screen d 8).coeff 1).coeff 0*r) + C (high8 p) * X := by
  have g := degrees d 8
  obtain ⟨v,u⟩:=eight i h
  unfold atZero at v u
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  rw [vertical_coeff g _ j 2 (by decide) (by decide),sum_range_succ,sum_range_one,
    pow_zero,mul_one,pow_one,coeff_add,coeff_C,coeff_C_mul,coeff_X]
  rcases j with _|j
  · simp [v]
  rcases j with _|j
  · simp [u,g 1 1 (by decide)]
  rw [g _ _ (by omega),g _ _ (by omega)]
  simp

end

end LineMarks
