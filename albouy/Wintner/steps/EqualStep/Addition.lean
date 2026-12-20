module

public import EqualStep.Atoms

@[expose] public section
namespace EqualStep.Pack
open Finset

variable {s : Site} {X : List ℝ} {x y : Wire} {r t : ℝ}

lemma Sound.add (p : Sound s X x r) (q : Sound s X y t) :
    Sound s X (total x y) (r+t) := by
  intro h
  simp only [total,Bool.and_eq_true] at h
  obtain ⟨d,ι,i,j,a,k,f,l,g,e⟩:=p h.1
  obtain ⟨d',κ,i',j',b,m,f',l',g',e'⟩:=q h.2
  let v:=x.den.lcm y.den
  let A:=v/x.den
  let B:=v/y.den
  refine ⟨Nat.lcm_ne_zero d d',ι ⊕ κ,inferInstance,inferInstance,
    Sum.elim (fun i => (A:ℤ)*a i) (fun j => (B:ℤ)*b j),Sum.elim k m,?_,?_,?_,?_⟩
  · intro j
    cases j with
    | inl n => exact (promote (f n) (f' (Classical.choice i'))).1
    | inr n => exact (promote (f (Classical.choice i)) (f' n)).2
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,abs_mul,Nat.abs_cast,←mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left l (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left l' (Nat.cast_nonneg _))
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_assoc,←mul_sum,g,g']
    rfl
  · have da : (A:ℝ)*x.den=v := by exact_mod_cast Nat.div_mul_cancel (Nat.dvd_lcm_left x.den y.den)
    have db : (B:ℝ)*y.den=v := by exact_mod_cast Nat.div_mul_cancel (Nat.dvd_lcm_right x.den y.den)
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Int.cast_mul,Int.cast_natCast,
      mul_assoc,←mul_sum,e,e']
    rw [←mul_assoc,da,←mul_assoc (B:ℝ),db,←mul_add]
    rfl

end EqualStep.Pack
