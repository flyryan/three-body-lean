module

public import MassCount.Turn

@[expose] public section
noncomputable section
namespace MassCount
open LineOpen Four LineGuard Set Filter Topology
open scoped Matrix Classical

abbrev Index := Fin 3 × ℝ × ℝ

/-- The partner of label 0, its mass and the mass of the remaining pair.
Keep just one partner when all four masses agree. -/
def patterns (S : Finset ℝ) : Finset Index :=
  (Finset.univ ×ˢ S.offDiag) ∪ ({0} ×ˢ S.diag)

def assign (d : Index) : Vec ℝ := Fin.cons d.2.1 (fun j=>if j=d.1 then d.2.1 else d.2.2)

variable {S : Finset ℝ}

theorem in_patterns {k : Fin 3} {x y : ℝ} :
    (k,x,y)∈patterns S ↔ x∈S ∧ y∈S ∧ (x=y → k=0) := by
  simp only [patterns, Finset.mem_union, Finset.mem_product, Finset.mem_univ, Finset.mem_offDiag,
    Finset.mem_diag, Finset.mem_singleton]
  by_cases e : x=y
  · subst y
    simp [and_comm]
  · simp [e]

theorem count (S : Finset ℝ) : (patterns S).card=3*S.card^2-2*S.card := by
  have d : Disjoint ((Finset.univ : Finset (Fin 3)) ×ˢ S.offDiag)
      (({0} : Finset (Fin 3)) ×ˢ S.diag) := by
    rw [Finset.disjoint_left]
    intro t h j
    exact (Finset.mem_offDiag.mp (Finset.mem_product.mp h).2).2.2
      (Finset.mem_diag.mp (Finset.mem_product.mp j).2).2
  rw [patterns, Finset.card_union_of_disjoint d, Finset.card_product, Finset.card_product,
    Finset.diag_card, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Finset.card_singleton,one_mul,pow_two]
  have h : S.card ≤ S.card*S.card := by nlinarith
  omega

theorem injective (S : Finset ℝ) : Set.InjOn assign (patterns S) := by
  rintro ⟨k,x,y⟩ hk ⟨l,w,z⟩ hl e
  have ex : x=w:=congrFun e 0
  subst w
  have h₁ : k=l := by
    by_contra n
    have exy : x=y := by simpa [assign,Ne.symm n] using (congrFun e l.succ).symm
    have exz : x=z := by simpa [assign,n] using congrFun e k.succ
    exact n (((in_patterns.mp hk).2.2 exy).trans ((in_patterns.mp hl).2.2 exz).symm)
  subst l
  obtain ⟨j,u⟩:=exists_ne k
  have ey : y=z:=by simpa [assign,u] using congrFun e j.succ
  rw [ey]

end MassCount
