import Jet
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Algebraic translation of polynomial identities

A polynomial in time belongs to the flow ring if every successive time
derivative at zero agrees with the given partial derivation graph. A
primitive relation holding initially is then an identity in time. This
works even when the coefficient field has algebraic relations and no
global differentiation operator is assumed.
-/
namespace Three.Jet
noncomputable section
open Polynomial
variable {F : Type*} [Field F] (J : Jet F) {p q : F[X]}

def start (p : F[X]) : Prop := J.atPair (p.eval 0) ((derivative p).eval 0)
def follows (p : F[X]) : Prop := ∀ n : ℕ, J.start (derivative^[n] p)

lemma start_add (hp : J.start p) (hq : J.start q) : J.start (p+q) := by
  unfold start
  rw [map_add,eval_add,eval_add]
  exact J.add hp hq

lemma start_mul (hp : J.start p) (hq : J.start q) : J.start (p*q) := by
  unfold start
  rw [derivative_mul,eval_add,eval_mul,eval_mul,eval_mul]
  exact J.mul hp hq

lemma follows_der (hp : J.follows p) : J.follows (derivative p) := by
  intro n
  exact hp (n+1)

lemma follows_cons (hp : J.start p) (h : J.follows (derivative p)) : J.follows p := by
  rintro (_|n)
  · exact hp
  · exact h n

lemma follows_zero : J.follows 0 := by
  intro n
  have z : derivative^[n] (0:F[X])=0 := Function.iterate_fixed (map_zero derivative) _
  simp only [z,start,eval_zero,map_zero]
  exact J.zero

lemma follows_add (hp : J.follows p) (hq : J.follows q) : J.follows (p+q) := by
  intro n
  have eq : derivative^[n] (p+q) = derivative^[n] p + derivative^[n] q := by
    induction n with
    | zero => rfl
    | succ m ih => simp only [Function.iterate_succ_apply',ih,map_add]
  rw [eq]
  exact J.start_add (hp n) (hq n)

lemma follows_neg (hp : J.follows p) : J.follows (-p) := by
  intro n
  have eq : derivative^[n] (-p) = -(derivative^[n] p) := by
    induction n with
    | zero => rfl
    | succ m ih => simp only [Function.iterate_succ_apply',ih,map_neg]
  rw [eq]
  unfold start
  rw [eval_neg,map_neg,eval_neg]
  exact J.neg (hp n)

lemma follows_prod (n : ℕ) (hp : J.follows p) (hq : J.follows q) :
    J.start (derivative^[n] (p*q)) := by
  induction n generalizing p q with
  | zero => exact J.start_mul (hp 0) (hq 0)
  | succ n ih =>
    rw [Function.iterate_succ_apply,derivative_mul]
    have eq (a b : F[X]) : derivative^[n] (a+b) = derivative^[n] a + derivative^[n] b := by
      clear ih
      induction n with
      | zero => rfl
      | succ m e => simp only [Function.iterate_succ_apply',e,map_add]
    rw [eq]
    exact J.start_add (ih (J.follows_der hp) hq) (ih hp (J.follows_der hq))

def lines : Subring F[X] where
  carrier := {p | J.follows p}
  zero_mem' := J.follows_zero
  one_mem' := J.follows_cons (by simpa [start] using J.one)
    (by rw [derivative_one];exact J.follows_zero)
  add_mem' := J.follows_add
  mul_mem' := fun hp hq n => J.follows_prod n hp hq
  neg_mem' := J.follows_neg

lemma der_mem (hp : p ∈ J.lines) : derivative p ∈ J.lines := J.follows_der hp

lemma c_mem {x : F} (h : J.atPair x 0) : C x ∈ J.lines :=
  J.follows_cons (by simpa [start] using h)
    (by rw [derivative_C]; exact J.follows_zero)

lemma shift_mem {x u : F} (hx : J.atPair x u) (hu : J.atPair u 0) :
    C x + C u*X ∈ J.lines := by
  apply J.follows_cons
  · simpa [start] using hx
  · simpa using (show J.follows (C u) from J.c_mem hu)

lemma initial_zero [CharZero F] (hp : p ∈ J.lines) (h : p.eval 0=0) : p=0 := by
  have z (n : ℕ) : (derivative^[n] p).eval 0=0 := by
    induction n with
    | zero => exact h
    | succ n hn =>
      rw [Function.iterate_succ_apply']
      exact J.vanishes ((show J.follows p from hp) n) hn
  ext n
  have zn := z n
  rw [← coeff_zero_eq_eval_zero,coeff_iterate_derivative,zero_add,
    Nat.descFactorial_self,nsmul_eq_mul] at zn
  rw [coeff_zero]
  exact (mul_eq_zero.mp zn).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

/-- The field of rational expressions in the initial values of line
polynomials. No assumptions about field generators are used. -/
def ratios : Subring F where
  carrier := {x | ∃ p ∈ J.lines, ∃ q ∈ J.lines, q.eval 0 ≠ 0 ∧ p.eval 0=x*q.eval 0}
  zero_mem' := ⟨0,J.lines.zero_mem,1,J.lines.one_mem,by simp,by simp⟩
  one_mem' := ⟨1,J.lines.one_mem,1,J.lines.one_mem,by simp,by simp⟩
  neg_mem' := by
    rintro x ⟨p,hp,q,hq,nq,e⟩
    exact ⟨-p,J.lines.neg_mem hp,q,hq,nq,by rw [eval_neg,e,neg_mul]⟩
  add_mem' := by
    rintro x y ⟨p,hp,q,hq,nq,e⟩ ⟨r,hr,s,hs,ns,f⟩
    exact ⟨p*s+r*q,J.lines.add_mem (J.lines.mul_mem hp hs) (J.lines.mul_mem hr hq),
      q*s,J.lines.mul_mem hq hs,by rw [eval_mul]; exact mul_ne_zero nq ns,by
        rw [eval_add,eval_mul,eval_mul,eval_mul,e,f];ring⟩
  mul_mem' := by
    rintro x y ⟨p,hp,q,hq,nq,e⟩ ⟨r,hr,s,hs,ns,f⟩
    exact ⟨p*r,J.lines.mul_mem hp hr,q*s,J.lines.mul_mem hq hs,
      by rw [eval_mul];exact mul_ne_zero nq ns,by rw [eval_mul,eval_mul,e,f];ring⟩

lemma ratio_inv {a : F} (ha : a ∈ J.ratios) : a⁻¹ ∈ J.ratios := by
  by_cases na : a=0
  · rw [na,inv_zero]; exact J.ratios.zero_mem
  obtain ⟨p,hp,q,hq,nq,e⟩ := ha
  exact ⟨q,hq,p,hp,by rw [e];exact mul_ne_zero na nq,by rw [e,inv_mul_cancel_left₀ na]⟩

lemma line_ratio (hp : p ∈ J.lines) : p.eval 0 ∈ J.ratios :=
  ⟨p,hp,1,J.lines.one_mem,by simp,by simp⟩

lemma fixed_ratio {x : F} (h : J.atPair x 0) : x ∈ J.ratios := by
  simpa using J.line_ratio (J.c_mem h)
lemma shift_ratio {x u : F} (hx : J.atPair x u) (hu : J.atPair u 0) : x ∈ J.ratios := by
  simpa using J.line_ratio (J.shift_mem hx hu)

/-- A square represented rationally at the initial point gives a square
of rational functions on the entire free line. -/
lemma square_on_line [CharZero F] (hp : p ∈ J.lines) {r : F}
    (hr : r ∈ J.ratios) (h : p.eval 0=r*r) :
    ∃ a b : F[X], b≠0 ∧ a*a=p*(b*b) := by
  obtain ⟨a,ha,b,hb,nb,e⟩ := hr
  refine ⟨a,b,fun bad => nb (by simp [bad]),?_⟩
  apply sub_eq_zero.mp
  apply J.initial_zero (J.lines.sub_mem (J.lines.mul_mem ha ha) (J.lines.mul_mem hp
    (J.lines.mul_mem hb hb)))
  simp only [eval_sub,eval_mul,e,h]
  ring

#print axioms square_on_line
end
end Three.Jet
