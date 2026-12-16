module

public import ThreeBody.ReadingWeights

/-! # The integer checks as sums over coordinates -/
@[expose] public section
noncomputable section
namespace ThreeBody.Recovery.Stored

variable {n : ℕ} {b : Row} {m : Rows}

lemma dot_empty (b : Row) : dot b [] = 0 := by cases b <;> rfl

lemma dot_eq (hb : b.length = n) (a : Row) :
    dot b a = ∑ j : Fin n, entry b j 0 * entry a j 0 := by
  subst n
  induction b generalizing a with
  | nil => simp [dot]
  | cons x xs ih =>
    cases a with
    | nil => simp [entry,dot_empty]
    | cons y ys =>
      rw [List.length_cons,Fin.sum_univ_succ,dot,ih ys]
      simp [entry]

lemma mass_eq (hb : b.length = n) :
    mass b = ∑ j : Fin n, |entry b j 0| := by
  subst n
  induction b with
  | nil => simp [mass]
  | cons x xs ih =>
    rw [List.length_cons,Fin.sum_univ_succ,mass,ih]
    simp [entry]

lemma total_eq (hm : m.length = n) (f : ℕ → Row → ℤ) (k : ℕ) :
    total f k m = ∑ i : Fin n, f (k+i.val) (entry m i []) := by
  subst n
  induction m generalizing k with
  | nil => simp [total]
  | cons x xs ih =>
    rw [List.length_cons,Fin.sum_univ_succ,total,ih (k+1)]
    simp [entry, Nat.add_comm, Nat.add_left_comm]

lemma every_entry {f : ℕ → Row → Bool} {i k : ℕ} (hm : everyRow f k m = true)
    (hi : i < m.length) : f (k+i) (entry m i []) = true := by
  induction m generalizing k i with
  | nil => simp at hi
  | cons a s ih =>
    obtain ⟨ha,hs⟩ := Bool.and_eq_true_iff.mp hm
    cases i with
    | zero => exact ha
    | succ i =>
      have h := ih hs (Nat.lt_of_succ_lt_succ hi)
      simpa [entry,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

def weight (w : Inverse) (i : Fin 12) := entry w.rows i []

theorem test_row {d : Data} {u v : ℕ} {D L : ℤ} {w : Inverse}
    (h : test d u v D L w = true) (i : Fin 12) :
    let b := weight w i
    b.length=14 ∧ entry b u 0=0 ∧ entry b v 0=0 ∧ mass b ≤ w.norm ∧ within d i b D L w.norm := by
  have hi : i.val < w.rows.length := (test_size h).1.symm ▸ i.isLt
  have he := every_entry (Bool.and_eq_true_iff.mp h).2 hi
  rw [Nat.zero_add] at he
  exact of_decide_eq_true he

def val (a : Row) (j : Slot) : ℝ := (entry a j 0 : ℤ)

def col {n : ℕ} (s : Rows) (k : Fin n) := val (entry s k [])

lemma dot_real (hb : b.length=14) (a : Row) :
    (dot b a : ℝ) = ∑ j : Slot, val b j * val a j := by
  rw [dot_eq hb]
  simp only [Int.cast_sum,Int.cast_mul,val,Slot]

lemma abs_real (hb : b.length=14) (a : Row) :
    (dot (b.map abs) a : ℝ) = ∑ j : Slot, |val b j| * val a j := by
  rw [dot_real (by rwa [List.length_map])]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [val,entry,List.getElem?_map]
  cases b[j.val]? <;> simp

lemma mass_real (hb : b.length=14) : (mass b : ℝ) = ∑ j : Slot, |val b j| := by
  rw [mass_eq hb]
  simp only [Int.cast_sum,Int.cast_abs,val,Slot]

end ThreeBody.Recovery.Stored
