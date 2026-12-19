module

public import Axis.Order

@[expose] public section
noncomputable section
namespace Axis
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation E Γ} {B : Subfield E} {x y z t : E} {r s : Γ}

variable {ι : Type} {A : Cluster ι B} {R : Rest ι B} {ξ P : E}


variable [CharZero E] [IsAlgClosed E]
namespace Rest

inductive Layers (R : Rest ι B) (P : E) (r x : Γ) : Prop where
  | nonzero (h : x=1)
  | one (h : x=r)
  | two (h : x=r^2)
  | three (card : 3 ≤ R.set.card) (h : x=r^3)
  | none (zero : R.val₀=0) (p : P=0) (a : R.m 0=0) (b : R.m 1=0) (h : x=0)

theorem layers (R : Rest ι B) (u : R.Radial) (L : R.set.card≤3)
    (h : Zone v B) (c : P∈B) (l : v t<1) (p : 0<v t) :
    Layers R P (v t) (v (R.F v t 0-P)) := by
  by_cases k : R.val₀=P
  case neg =>
    apply Layers.nonzero
    apply same _ (h.fixed (B.sub_mem R.val_fixed c) (sub_ne_zero.mpr k))
    rw [sub_sub_sub_cancel_right]
    exact (R.F_error h l bzero).trans_lt l
  have C := R.cubic u h l
  have Q := R.quadratic u h l
  have D := R.linear_radial u h l
  rw [k] at C Q D
  by_cases m : R.m 0=0
  case neg =>
    apply Layers.one
    have j := lead_term (n:=1) (x:=R.F v t 0-P) p l (h.fixed (R.m_fixed 0) m)
      (by rwa [pow_one,sub_sub])
    rwa [pow_one] at j
  by_cases n : R.m 1=0
  case neg =>
    apply Layers.two
    have w : v (R.m 1*(3/2))=1 := by rw [map_mul, h.fixed (R.m_fixed 1) n,exact_quot h 3 2,one_mul]
    apply lead_term (n:=2) p l w
    rw [sub_sub]
    simpa only [m,zero_mul,add_zero] using Q
  by_cases f : ∀ j<R.set.card, R.m j=0
  · have e := R.all_fixed u v t f
    have e' : R.val₀=0 := by
      have g := low_moments (x:=fun i => η (R.a i)) (a:=fun i => R.w i*R.a i) f
        (fun w => 1/(1+w))
      refine (Finset.sum_congr rfl ?_).trans g
      intro i hi
      have eq : (1-(R.a i)^2)*(1+η (R.a i))=1 := by
        unfold η; field_simp [(R.ha i hi).nz];ring
      rw [(div_eq_iff (right_ne_zero_of_mul (eq ▸ one_ne_zero))).mpr eq.symm,
        mul_assoc]
    exact .none e' (k.symm.trans e') m n (by rw [e,k,sub_self,map_zero])
  have j : 3≤R.set.card := by
    by_contra! bad
    apply f;intro i hi
    have : i ≤ 1 := by omega
    interval_cases i <;> assumption
  have e : R.m 2≠0 := by
    intro eq
    apply f;intro i hi
    have : i ≤ 2 := by omega
    interval_cases i <;> assumption
  apply Layers.three j
  have w : v ((R.m 1+5*R.m 2)/2)=1 := by
    rw [n,zero_add,map_div₀,map_mul,h.number 5,h.fixed (R.m_fixed 2) e,h.two,one_mul,div_one]
  apply lead_term (n:=3) p l w
  rw [sub_sub]
  simpa only [m,n,zero_mul,add_zero] using C
end Rest
end Axis
