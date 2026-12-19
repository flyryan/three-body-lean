module

public import Axis.Isolated

@[expose] public section
noncomputable section
namespace Axis
open Four Finset
variable {F ι : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {D : Derivation ℤ F F}

variable {m b z : Label→F} {i j k l : Label}


def Turn (m b z : Label→F) :=
  ∃ i j k l, All i j k l ∧ m i=m j ∧ b i= -b j ∧ z i=z j ∧ b k=0 ∧ b l=0

def Mirror (m b z : Label→F) :=
  ∃ i j k l, All i j k l ∧ m i=m j ∧ m k=m l ∧
    b i=b j ∧ b k=b l ∧ z i= -z j ∧ z k= -z l

namespace Full
variable (u : Full D m b z)
include u

theorem turns (M : ∀ n, 0<m n) (r : Matched D m b z)
    (c : Moving D b z i j) (d : All i j k l) (p : Mate m b z i j i k) :
    Turn m b z := by
  have i₀ := u.at_axis r c d p
  have l₀ := u.adjacent d p
  have E := (u.adjacent_eq M d p).1
  have h := u.center
  rw [d.sum,i₀,l₀,mul_zero,mul_zero,add_zero,zero_add,E,←mul_add] at h
  have g := (mul_eq_zero.mp h).resolve_left (u.nz k)
  have e := eq_neg_of_add_eq_zero_left g
  refine ⟨j,k,i,l,d.roll.last,E,e,?_,i₀,l₀⟩
  have s := u.orth
  rw [d.sum,i₀,l₀,mul_zero,mul_zero,zero_mul,zero_mul,add_zero,zero_add,E,e,
    mul_neg,neg_mul,neg_add_eq_zero] at s
  exact mul_left_cancel₀ (mul_ne_zero (u.nz k) (i₀ ▸ p.2.1).symm) s

omit [IsStrictOrderedRing F] in
theorem far (d : All i j k l) (p : Mate m b z i j k l) : ∀ n,b n≠0 := by
  intro n
  rcases d.cases n with rfl|rfl|rfl|rfl
  · exact u.distinct_first d p
  · exact u.distinct_first d.first p.swap
  · exact u.distinct_first d.roll.roll p.exchange
  exact u.distinct_first d.roll.roll.first p.exchange.swap

theorem central_pair (r : Matched D m b z) (n : ∀ a, b a≠0)
    (h : Moving D b z i j) : 2*(m i*b i)*(b i-b j) = normB m b := by
  obtain ⟨k,l,d,p|p|p⟩ := r.which h
  · exact u.separate d p
  · exact (n _ (u.adjacent d p)).elim
  exact (n _ (u.adjacent d.first p)).elim

end Full
end Axis
