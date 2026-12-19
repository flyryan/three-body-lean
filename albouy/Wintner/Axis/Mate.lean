module

public import Axis.Line

@[expose] public section
noncomputable section
namespace Axis
open Four Finset
variable {F ι : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {D : Derivation ℤ F F}

variable {m b z : Label→F} {i j k l : Label}


def share (m b : Label→F) (i j : Label) := m i*m j / |b i-b j|
def Moving (D : Derivation ℤ F F) (b z : Label→F) (i j : Label) :=
  b i ≠ b j ∧ D (z i) ≠ D (z j)

def Mate (m b z : Label→F) (i j k l : Label) :=
  b i≠b j ∧ b k≠b l ∧ proj b z i j + proj b z k l=0 ∧ share m b i j=share m b k l

def Matched (D : Derivation ℤ F F) (m b z : Label→F) :=
  ∀ i j, Moving D b z i j → ∃ k l, Mate m b z i j k l ∧
    ¬(i=k ∧ j=l) ∧ ¬(i=l ∧ j=k)

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem Moving.rev (p : Moving D b z i j) : Moving D b z j i := ⟨p.1.symm,p.2.symm⟩

omit [IsStrictOrderedRing F] in
theorem share_reverse (m b : Label→F) (i j : Label) : share m b j i=share m b i j := by
  unfold share;rw [mul_comm,abs_sub_comm]

omit [IsStrictOrderedRing F] in
theorem Mate.swap (p : Mate m b z i j k l) : Mate m b z j i k l :=
  ⟨p.1.symm,p.2.1,by rw [proj_reverse];exact p.2.2.1,by rw [share_reverse];exact p.2.2.2⟩
omit [IsStrictOrderedRing F] in
theorem Mate.change (p : Mate m b z i j k l) : Mate m b z i j l k :=
  ⟨p.1,p.2.1.symm,by rw [proj_reverse b z k l];exact p.2.2.1,
    by rw [share_reverse m b k l];exact p.2.2.2⟩
omit [IsStrictOrderedRing F] in
theorem Mate.exchange (p : Mate m b z i j k l) : Mate m b z k l i j :=
  ⟨p.2.1,p.1,by rw [add_comm];exact p.2.2.1,p.2.2.2.symm⟩

omit [IsStrictOrderedRing F] in
theorem Matched.which (r : Matched D m b z) (h : Moving D b z i j) :
    ∃ k l, All i j k l ∧
    (Mate m b z i j k l ∨ Mate m b z i j i k ∨ Mate m b z j i j k) := by
  obtain ⟨k,l,p,u,v⟩ := r i j h
  have ij : i≠j := fun a => p.1 (congrArg b a)
  have kl : k≠l := fun a => p.2.1 (congrArg b a)
  by_cases a : i=k
  · subst k
    obtain ⟨s,t⟩ := All.complete ij kl (fun e => u ⟨rfl,e⟩)
    exact ⟨l,s,t,Or.inr (Or.inl p)⟩
  by_cases c : i=l
  · subst l
    obtain ⟨s,t⟩ := All.complete ij kl.symm (fun e => v ⟨rfl,e⟩)
    exact ⟨k,s,t,Or.inr (Or.inl p.change)⟩
  by_cases d : j=k
  · subst k
    obtain ⟨s,t⟩ := All.complete ij c kl
    exact ⟨l,s,t,Or.inr (Or.inr p.swap)⟩
  by_cases f : j=l
  · subst l
    obtain ⟨s,t⟩ := All.complete ij a kl.symm
    exact ⟨k,s,t,Or.inr (Or.inr p.swap.change)⟩
  exact ⟨k,l,⟨ij,a,c,d,f,kl⟩,Or.inl p⟩

end Axis
