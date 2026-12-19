import FreedomCartesian

/-! Independent velocity equations can be counted one coordinate
at a time. A least-degree equation has nonzero first derivative at
the generic point in characteristic zero. -/
namespace Three.RealPhase.Data.Freedom
noncomputable section
open Polynomial Symmetry
variable {K : Type} [Field K]
abbrev constK : K →+* Poly K := MvPolynomial.C
abbrev varK (i : Idx) : Poly K := MvPolynomial.X i

def restricts (I : Ideal (Poly K)) (i : Idx) :=
  ∃ f : Polynomial K, f≠0 ∧ eval₂ constK (varK i) f∈I

def shift (i : Idx) : Poly K → Poly K :=
  derivVec (fun j => if i=j then 1 else 0)

lemma shift_law (i : Idx) : Law (shift i : Poly K → Poly K) := deriv_law _

lemma diff (i j : Idx) (f : Polynomial K) :
    shift i (eval₂ constK (varK j) f)=
      eval₂ constK (varK j) (Polynomial.derivative f)*(if i=j then 1 else 0) := by
  have d := shift_law (K:=K) i
  have a (r : K) : shift i (constK r)=0 := derivVec_C _ _
  have b : shift i (varK j : Poly K)=(if i=j then 1 else 0) := derivVec_X _ _
  induction f using Polynomial.induction_on with
  | C r => rw [eval₂_C,a,derivative_C,eval₂_zero,zero_mul]
  | add f g h k => rw [eval₂_add,d.add,h,k,map_add,eval₂_add,add_mul]
  | monomial n r h =>
    rw [pow_succ,←mul_assoc,derivative_mul,derivative_X,mul_one,eval₂_mul,prodD d,h,
      eval₂_add,eval₂_X,b]
    simp only [eval₂_mul,eval₂_X];ring

variable {I : Ideal (Poly K)} {i : Idx}
lemma release [CharZero K] (p : I.IsPrime) (e : restricts I i) :
    core (shift_law i) I<I := by
  obtain ⟨f,n,c⟩ := e
  induction z : f.natDegree using Nat.strong_induction_on generalizing f with
  | ind k ih =>
    have d : f.natDegree≠0 := by
      intro w
      rw [eq_C_of_natDegree_eq_zero w,eval₂_C] at c
      have r : f.coeff 0≠0 := fun v => n (by rw [eq_C_of_natDegree_eq_zero w,v,map_zero])
      exact p.ne_top (Ideal.eq_top_of_isUnit_mem _ c ((isUnit_iff_ne_zero.mpr r).map constK))
    by_cases u : eval₂ constK (varK i) (Polynomial.derivative f)∈I
    · exact ih _ (by rw [←z];exact natDegree_derivative_lt d) _
        (fun y => d (derivative_eq_zero.mp y)) u rfl
    exact proper_core (shift_law i) c (by rw [diff,ite_eq_left rfl,mul_one];exact u)

lemma many [CharZero K] (p : I.IsPrime) (s : Finset Idx)
    (e : ∀ i∈s, restricts I i) : (s.card:ℕ∞)≤I.height := by
  induction s using Finset.induction_on generalizing I with
  | empty => simp
  | @insert i s hi ih =>
    have b := release p (e _ (Finset.mem_insert_self _ _))
    have q := core_prime constK (shift_law i) p
    have g := ih q (by
      intro j w
      obtain ⟨f,n,h⟩ := e j (Finset.mem_insert_of_mem w)
      exact ⟨f,n,core_fixed (shift_law i)
        (by rw [diff,ite_eq_right (show i≠j from fun k => hi (k.symm ▸ w)),mul_zero]) h⟩)
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    exact (add_le_add_left g _).trans (Ideal.height_add_one_le_of_lt_of_isPrime b)

end
end Three.RealPhase.Data.Freedom
