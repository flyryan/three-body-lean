module

public import Axis.Mate

@[expose] public section
noncomputable section
namespace Axis
open Four Finset
variable {F ι : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {D : Derivation ℤ F F}

variable {m b z : Label→F} {i j k l : Label}


abbrev Edge := Label × Label

def pairs : Finset Edge := univ.filter (fun p => p.1<p.2)
def activeSet (b : Label→F) := pairs.filter (fun p => b p.1≠b p.2)
def X (b z : Label→F) (p : Edge) := proj b z p.1 p.2
def Wt (m b : Label→F) (p : Edge) := share m b p.1 p.2

theorem six : pairs.card =6 := by decide
omit [Field F] [IsStrictOrderedRing F] in
theorem belongs {p : Edge} : p∈activeSet b ↔ p.1<p.2 ∧ b p.1≠b p.2 := by
  simp only [activeSet,pairs,mem_filter,mem_univ,true_and]

namespace Full
variable (u : Full D m b z)
include u
omit [IsStrictOrderedRing F] in
theorem projected : Set.InjOn (X b z) (activeSet b) := by
  rintro ⟨i,j⟩ p ⟨k,l⟩ q e
  obtain ⟨a,b⟩ := belongs.mp p
  obtain ⟨c,d⟩ := belongs.mp q
  have f := u.unique b d e
  have m := (f i).mp (Or.inl rfl)
  have n := (f j).mp (Or.inr rfl)
  change i<j at a
  change k<l at c
  change i=k ∨ i=l at m
  change j=k ∨ j=l at n
  rcases m with rfl|rfl <;> rcases n with rfl|rfl <;> first | rfl | exact (lt_irrefl _ a).elim | exact (lt_asymm a c).elim
omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem varies (p : Moving D b z i j) : D (proj b z i j)≠0 := by
  rw [proj,D.leibniz_div,map_sub,map_sub (f:=D) (b i), show D (b i)=0 from u.fixed _,
     show D (b j)=0 from u.fixed _,sub_zero,smul_zero,sub_zero]
  simp only [smul_eq_mul]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (sub_ne_zero.mpr p.1)))
    (mul_ne_zero (sub_ne_zero.mpr p.1) (sub_ne_zero.mpr p.2))

theorem matched {d : Edge→F}
    (h : Bundle D (activeSet b) (X b z) d (Wt m b)) : Matched D m b z := by
  have s (i j : Label) (l : i<j) (p : Moving D b z i j) :
      ∃ k l, Mate m b z i j k l ∧ ¬(i=k ∧ j=l) ∧ ¬(i=l ∧ j=k) := by
    have t : (i,j) ∈ activeSet b := belongs.mpr ⟨l,p.1⟩
    obtain ⟨⟨k,f⟩,a,q,n,e⟩ := h.opposite t (u.varies p)
    obtain ⟨m,g⟩ := belongs.mp a
    refine ⟨k,f,⟨p.1,g,?_,e⟩,?_,?_⟩
    · change proj b z k f= -proj b z i j at n
      rw [n,add_neg_cancel]
    · rintro ⟨rfl,rfl⟩;exact q rfl
    rintro ⟨rfl,rfl⟩;exact l.not_gt m
  intro i j p
  rcases lt_or_gt_of_ne (show i≠j from fun e => p.1 (congrArg b e)) with l|l
  · exact s i j l p
  obtain ⟨k,f,a,c,d⟩ := s j i l p.rev
  exact ⟨k,f,a.swap,(fun e => d e.symm),(fun e => c e.symm)⟩
end Full
end Axis
