module

public import Axis.Turns

@[expose] public section
noncomputable section
namespace Axis
open Four Finset
variable {F ι : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {D : Derivation ℤ F F}

variable {m b z : Label→F} {i j k l : Label}

namespace Full
variable (u : Full D m b z)
include u


theorem transverse (r : Matched D m b z) (n : ∀ a, b a≠0)
    (h : Moving D b z i j) (k : Label) : b i=b k ∨ b j=b k := by
  have f (i j : Label) (h : Moving D b z i j) (v : Moving D b z i k) : b j=b k := by
    have p := (u.central_pair r n h).trans (u.central_pair r n v).symm
    exact sub_right_injective (mul_left_cancel₀
      (mul_ne_zero two_ne_zero (mul_ne_zero (u.nz i) (n i))) p)
  by_contra! e
  by_cases p : D (z i)=D (z k)
  · exact e.1 (f j i h.rev ⟨e.2,fun t => h.2 (p.trans t.symm)⟩)
  exact e.2 (f i j h ⟨e.1,p⟩)

theorem twins (d : All i j k l) (p : Mate m b z i j k l)
    (v : b i=b k) (w : b j=b l) : m i=m k := by
  have h := (u.separate d p).trans (u.separate d.roll.roll p.exchange).symm
  rw [←v,←w] at h
  have e := mul_right_cancel₀ (sub_ne_zero.mpr p.1) h
  exact mul_right_cancel₀ (u.distinct_first d p) (mul_left_cancel₀ two_ne_zero e)

theorem reflected (d : All i j k l) (p : Mate m b z i j k l)
    (v : b i=b k) (w : b j=b l) : m i=m k ∧ z i= -z k := by
  have m₀ := u.twins d p v w
  have e := u.mean
  have g := u.orth
  rw [d.sum,←m₀] at e
  rw [d.sum,←m₀,←v,←w] at g
  refine ⟨m₀,eq_neg_of_add_eq_zero_left ?_⟩
  apply mul_left_cancel₀ (mul_ne_zero (u.nz i) (sub_ne_zero.mpr p.1))
  linear_combination g - b j * e

theorem exactly (d : All i j k l) (p : Mate m b z i j k l)
    (v : b i=b k) (w : b j=b l) : Mirror m b z := by
  obtain ⟨a,f⟩ := u.reflected d p v w
  obtain ⟨g,e⟩ := u.reflected d.first.last p.swap.change w v
  exact ⟨i,k,j,l,d.mid,a,g,v,w,f,e⟩

theorem mirror (r : Matched D m b z) (c : Moving D b z i j)
    (d : All i j k l) (p : Mate m b z i j k l) : Mirror m b z := by
  have n := u.far d p
  rcases u.transverse r n c k with a|a <;> rcases u.transverse r n c l with e|e
  · exact (p.2.1 (a.symm.trans e)).elim
  · exact u.exactly d p a e
  · exact u.exactly d.last p.change e a
  exact (p.2.1 (a.symm.trans e)).elim

theorem symmetry (M : ∀ n, 0<m n) (r : Matched D m b z)
    (c : Moving D b z i j) : Turn m b z ∨ Mirror m b z := by
  obtain ⟨k,l,d,p|p|p⟩ := r.which c
  · exact .inr (u.mirror r c d p)
  · exact .inl (u.turns M r c d p)
  exact .inl (u.turns M r c.rev d.first p)

end Full
end Axis
