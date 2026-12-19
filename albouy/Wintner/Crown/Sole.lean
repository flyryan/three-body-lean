module

public import Crown.Cancel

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
lemma active (z : check X Y Z F r s a b i≠0) :
    Hit X Y Z r s a i ∨ Hit X Y Z r s b i := by
  by_contra! h
  exact z (by simp [check,atom,h.1,h.2])

lemma Test.sole (h : Test X Y Z m F) (c : Chart X Y Z) (p : Twin X Y Z m a b)
    (q : check X Y Z F r s a b i≠0)
    (all : ∀ j, ¬matched X Y Z m j → (Hit X Y Z r s a j ∨ Hit X Y Z r s b j) →
      j=i ∨ Opp X Y Z i j) : matched X Y Z m i := by
  by_contra w
  have n : m i≠0 := fun e=> w (h.support i e)
  let g := fun j => if matched X Y Z m j then 0 else m j * check X Y Z F r s a b j
  have e : ∑ j,g j=0 := h.cancel c p r s
  have d : g i=m i * check X Y Z F r s a b i := by simp [g,w]
  have kind (j : ι) (b : g j≠0) : ¬matched X Y Z m j ∧ (j=i ∨ Opp X Y Z i j) := by
    have u : ¬matched X Y Z m j := fun r=> b (by simp [g,r])
    exact ⟨u,all j u (active (F:=F) (by intro v; exact b (by simp [g,v])))⟩
  have ex : ∃ j,j≠i ∧ g j≠0 := by
    by_contra! v
    rw [sum_eq_single i (fun j _ t=>v j t) (by simp),d] at e
    exact (mul_ne_zero n q) e

  obtain ⟨j,x,y⟩ := ex
  obtain ⟨l,o⟩ := kind j y
  have z := o.resolve_left x
  have f : (∑ a ∈ ({i,j} : Finset ι),g a)=∑ a,g a := by
    refine sum_subset (subset_univ _) fun a _ k=>?_
    by_contra t
    apply k
    rcases (kind a t).2 with v|v
    · simp [v]
    simp [same c v z]
  rw [←f,sum_pair x.symm,d,show g j=m j * check X Y Z F r s a b j by simp [g,l],
    h.across p.toOpp z,mul_neg,←sub_eq_add_neg,←sub_mul] at e
  exact w ⟨j,z,((sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right q))).symm⟩

end Crown
