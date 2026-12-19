module

public import Four.Model

/-! Ordered lists of the four labels. -/
@[expose] public section
noncomputable section
namespace Four

abbrev Label := Fin 4

structure All (i j k l : Label) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  il : i ≠ l
  jk : j ≠ k
  jl : j ≠ l
  kl : k ≠ l

namespace All
variable {i j k l : Label}

theorem complete (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ∃ l, All i j k l := by
  have h : ({i,j,k} : Finset Label) ≠ Finset.univ := by
    intro e
    have := congrArg Finset.card e
    simp [ij,ik,jk,Label] at this
  obtain ⟨l,n⟩ := not_forall.mp (mt Finset.eq_univ_of_forall h)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at n
  exact ⟨l,ij,ik,Ne.symm n.1,jk,Ne.symm n.2.1,Ne.symm n.2.2⟩

theorem fill (i : Label) : ∃ j k l, All i j k l := by
  obtain ⟨j,ji⟩ := exists_ne i
  have h : ({i,j} : Finset Label) ≠ Finset.univ := by
    intro e
    have := congrArg Finset.card e
    simp [Ne.symm ji,Label] at this
  obtain ⟨k,m⟩ := not_forall.mp (mt Finset.eq_univ_of_forall h)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at m
  exact ⟨j,k,complete (Ne.symm ji) (Ne.symm m.1) (Ne.symm m.2)⟩

variable (h : All i j k l)
include h

theorem univ : (Finset.univ : Finset Label) = {i,j,k,l} := by
  symm
  exact Finset.eq_univ_of_card _ (by simp [h.ij,h.ik,h.il,h.jk,h.jl,h.kl,Label])

theorem cases (u : Label) : u=i ∨ u=j ∨ u=k ∨ u=l := by
  have hu := Finset.mem_univ u
  rwa [h.univ,Finset.mem_insert,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at hu

theorem sum {A : Type} [AddCommMonoid A] (f : Label → A) :
    ∑ u, f u = f i + (f j + (f k + f l)) := by
  rw [h.univ]
  simp [h.ij,h.ik,h.il,h.jk,h.jl,h.kl]

theorem first : All j i k l := ⟨h.ij.symm,h.jk,h.jl,h.ik,h.il,h.kl⟩
theorem mid : All i k j l := ⟨h.ik,h.ij,h.il,h.jk.symm,h.kl,h.jl⟩
theorem last : All i j l k := ⟨h.ij,h.il,h.ik,h.jl,h.jk,h.kl.symm⟩
theorem roll : All j k l i := ⟨h.jk,h.jl,h.ij.symm,h.kl,h.ik.symm,h.il.symm⟩

end All

end Four
