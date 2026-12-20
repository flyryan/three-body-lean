module

public import LineBalance.Scale

@[expose] public section
noncomputable section
namespace LineBalance
open Four LineCensus Set
open scoped Matrix Classical

variable {X m n : Label→ℝ} {κ ρ a b c t : ℝ}

variable {S : Finset ℝ}

private lemma two_magnitudes (h : S.card≤2) (f : a∈S) (g : b∈S)
    (r : c∈S) (s : t∈S) (v : a≠b) : |c-t| ≤ |a-b| := by
  have e : ({a,b} : Finset ℝ)=S:= by
    apply Finset.eq_of_subset_of_card_le
    · simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro f g
    simpa [v] using h
  rw [←e] at r s
  simp only [Finset.mem_insert,Finset.mem_singleton] at r s
  rcases r with rfl|rfl <;> rcases s with rfl|rfl <;>
    simp [abs_sub_comm]

/-- On a symmetric velocity line a list using at most two distinct masses
can turn precisely when the masses themselves reflect. -/
theorem two_values (h : S.card≤2) (p : ∀ x∈S,0<x) (x : 0<a) (y : 0<b) :
    choices S a b a=matched S := by
  apply Finset.Subset.antisymm _ (contained x y p)
  intro m g
  obtain ⟨r,k⟩:=picked.mp g
  by_contra w
  have e:=inner_neq p g w
  exact (wider (positive p g) k e).not_ge
    (two_magnitudes h (r 2) (r 1) (r 0) (r 3) e.symm)

end LineBalance
