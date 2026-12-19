module

public import Four.Witness

/-! A fixed nontrivial permutation preserves both masses and the entire
distance history by central inversion. -/
@[expose] public section
noncomputable section
namespace Four
open Tilt
open scoped Matrix

def opposite (i j k l : Label) : Equiv.Perm Label :=
  (Equiv.swap i k) * (Equiv.swap j l)

variable {i j k l : Label} {m : Label → ℝ} {I : Set ℝ} {q v : ℝ → Row Label ℝ}
    {u : ℝ}

theorem All.values (h : All i j k l) :
    opposite i j k l i = k ∧ opposite i j k l j = l ∧
      opposite i j k l k = i ∧ opposite i j k l l = j := by
  simp only [opposite,Equiv.Perm.mul_apply,Equiv.swap_apply_left,Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne h.ij h.il,
    Equiv.swap_apply_of_ne_of_ne h.jk.symm h.kl,
    Equiv.swap_apply_of_ne_of_ne h.il.symm h.kl.symm,
    Equiv.swap_apply_of_ne_of_ne h.ij.symm h.jk]
  trivial

theorem All.masses (h : All i j k l) (a : m i = m k) (b : m j = m l) (r : Label) :
    m (opposite i j k l r) = m r := by
  obtain ⟨w,x,y,z⟩ := h.values
  rcases h.cases r with e|e|e|e <;> rw [e] <;> simp only [w,x,y,z,a,b]

theorem All.negative (h : All i j k l) (x : Row Label ℝ) :
    Linked (opposite i j k l) 0 false x ↔ x i + x k = x j + x l := by
  obtain ⟨a,b,c,d⟩ := h.values
  constructor
  · intro g
    have v := g i j
    simp only [move,mirror,a,b,Bool.false_eq_true,ite_false,dotProduct_zero,
      div_zero,zero_smul,sub_zero] at v
    exact (sub_eq_zero.mp (show x i+x k - (x j+x l) = 0 by
      rw [show x i+x k - (x j+x l) = (x i-x j)+(x k-x l) by abel,v,neg_add_cancel]))
  intro e
  have z (r) : x r + x (opposite i j k l r) = x j + x l := by
    rcases h.cases r with t|t|t|t <;> rw [t] <;> simp only [a,b,c,d]
    · exact e
    · rw [add_comm];exact e
    rw [add_comm]
  intro r s
  have g := (z r).trans (z s).symm
  simp only [move,mirror,Bool.false_eq_true,ite_false,dotProduct_zero,div_zero,zero_smul,sub_zero]
  rw [← sub_eq_zero,sub_neg_eq_add,show x r - x s + (x (opposite i j k l r) -
    x (opposite i j k l s)) = x r+x (opposite i j k l r) -
      (x s+x (opposite i j k l s)) by abel,g,sub_self]

def Parallelogram (m : Label → ℝ) (I : Set ℝ) (q v : ℝ → Row Label ℝ) : Prop :=
  ∃ i j k l, All i j k l ∧ m i=m k ∧ m j=m l ∧
    ∀ t ∈ I, q t i + q t k = q t j + q t l ∧ v t i + v t k = v t j + v t l

theorem Physical.opposites (s : Physical m I q v) (hu : u ∈ I)
    (h : All i j k l) (a : m i=m k) (b : m j=m l)
    (p : q u i + q u k = q u j + q u l) (g : v u i + v u k = v u j + v u l) :
    Parallelogram m I q v := by
  have z := s.propagate hu i (h.masses a b) ((h.negative _).mpr p) ((h.negative _).mpr g)
  exact ⟨i,j,k,l,h,a,b,fun t ht => ⟨(h.negative _).mp (z t ht).1,(h.negative _).mp (z t ht).2⟩⟩

end Four
