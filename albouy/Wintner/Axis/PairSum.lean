module

public import Axis.Balance
public import Axis.FourEdges

/-! A sum of directed interactions becomes a sum over the six edges. -/
@[expose] public section
noncomputable section
namespace Axis
open Four Tilt Finset
open scoped Matrix
variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Roots F]
    {D : Derivation ℤ F F} {m b z : Label→F} {q v : Row Label F}
    {i j k l : Label} {L u : V F}


omit [LinearOrder F] [IsStrictOrderedRing F] [Roots F] in
theorem pairs_sum (f : Label→Label→F) (h : ∀ i,f i i=0) :
    ∑ i,∑ j,f i j = ∑ p∈pairs,(f p.1 p.2+f p.2 p.1) := by
  let a (p : Edge) := if p.1<p.2 then f p.2 p.1 else 0
  have e : ∑ p,a p = ∑ p : Edge,a (p.2,p.1) := (Equiv.sum_comp (Equiv.prodComm Label Label) a).symm
  rw [pairs,sum_add_distrib,sum_filter,sum_filter]
  change _= _ + ∑ p,a p
  rw [e,←sum_add_distrib,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  change f i j = (if i<j then f i j else 0) + if j < i then f i j else 0
  rcases lt_trichotomy i j with b|rfl|b
  · simp [b,b.not_gt]
  · simp [h]
  simp [b,b.not_gt]

def pairForce (m b t : Label→F) (q : Row Label F) (p : Edge) :=
  m p.1*m p.2*(b p.1-b p.2)*(t p.1-t p.2) / len (q p.1-q p.2)^3

namespace Platform
variable {x : Label→F} (p : Platform D m q L u x b)
include p

theorem pair_balance (t : Label→F) (e : ∑ i,m i*b i*t i=0) :
    ∑ a∈activeSet b, pairForce m b t q a=0 := by
  let f (i j : Label) := m i*t i*((m j*(len (q j-q i))⁻¹^3)*((b j-b i)*(u ⬝ᵥ u)))
  have r := p.constraint t e
  simp only [force,sum_dotProduct,smul_dotProduct,p.dot,smul_eq_mul,mul_sum] at r
  change ∑ i,∑ j,f i j=0 at r
  rw [pairs_sum f (by intro i;simp [f])] at r
  have h (i j : Label) : f i j+f j i= -(u ⬝ᵥ u)*pairForce m b t q (i,j) := by
    unfold f pairForce
    rw [len_sub (q j) (q i)]
    simp only [div_eq_mul_inv,inv_pow]
    ring
  rw [activeSet,sum_filter]
  apply mul_left_cancel₀ (neg_ne_zero.mpr (dot_pos p.trans).ne')
  conv_rhs => rw [mul_zero,←r]
  rw [mul_sum]
  refine sum_congr rfl ?_
  rintro ⟨i,j⟩ _
  rw [h]
  by_cases g : b i=b j
  · simp [g,pairForce]
  simp [g]
end Platform
end Axis
