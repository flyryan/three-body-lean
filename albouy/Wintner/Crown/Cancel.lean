module

public import Crown.Twins

@[expose] public section
noncomputable section
namespace Crown
open Set Filter Topology Polynomial

open Finset Ridge
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {X Y Z K m : ι → ℝ} {s r t w : ℝ} {a b c d i j k : ι}
local notation "L" => layer X Z r


variable {F : ℝ→ℝ→ℝ→ℝ}

omit [Fintype ι] in
lemma same (c : Chart X Y Z) (p : Opp X Y Z i j) (q : Opp X Y Z i k) :
    j=k := c.unique _ _ (p.east.trans q.east.symm) (p.north.trans q.north.symm)

def partner (X Y Z m : ι→ℝ) (i : ι) : ι :=
  if w : matched X Y Z m i then w.choose else i

omit [Fintype ι] in
lemma chosen (w : matched X Y Z m i) : Twin X Y Z m i (partner X Y Z m i) := by
  rw [partner,dite_eq_left w]
  exact w.choose_spec

omit [Fintype ι] in
lemma twice (c : Chart X Y Z) (m : ι→ℝ) :
    Function.Involutive (partner X Y Z m) := by
  intro i
  by_cases e : matched X Y Z m i
  · have d := (chosen e).rev
    have v := chosen (show matched X Y Z m (partner X Y Z m i) from ⟨_,d⟩)
    exact same c v.toOpp d.toOpp
  simp [partner,e]

def check (X Y Z : ι→ℝ) (F : ℝ→ℝ→ℝ→ℝ) (r s : ℝ) (a b i : ι) :=
  atom X Y Z F r s a i + atom X Y Z F r s b i

lemma Test.across (h : Test X Y Z m F) (p : Opp X Y Z a b) (q : Opp X Y Z i j)
    (r s : ℝ) : check X Y Z F r s a b j = -check X Y Z F r s a b i := by
  rw [check,check,h.flip p q,h.flip p.rev q]
  ring

lemma Test.cancel (h : Test X Y Z m F) (c : Chart X Y Z) (p : Twin X Y Z m a b)
    (r s : ℝ) :
    ∑ j, (if matched X Y Z m j then 0 else m j * check X Y Z F r s a b j) = 0 := by
  let g := fun j => m j * check X Y Z F r s a b j
  have zero : ∑ j,g j=0 := by
    simp only [g,check,mul_add,sum_add_distrib]
    exact h.balance p r s
  have aux (i) :
      2*(if matched X Y Z m i then 0 else g i) = g i + g (partner X Y Z m i) := by
    by_cases z : matched X Y Z m i
    · rw [ite_eq_left z]
      simp only [g,(chosen z).eq,h.across p.toOpp (chosen z).toOpp]
      ring
    · simp [z,partner,two_mul]
  have e := Equiv.sum_comp (twice c m).toPerm g
  have f := Finset.sum_congr (s₁:=univ) (s₂:=univ) rfl fun i _ => aux i
  rw [←mul_sum,sum_add_distrib,zero,show (∑ i,g (partner X Y Z m i))=0 from e.trans zero,
    zero_add] at f
  exact (mul_eq_zero.mp f).resolve_left (by norm_num)

end Crown
