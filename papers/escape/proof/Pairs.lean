import Jet
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Div
/-!
Coefficientwise partial derivatives and evaluation at a prospective
new generator. No calculus or analytic continuation is involved.
-/
namespace Three.Jet
noncomputable section
open Polynomial
variable {F : Type*} [Field F] (J : Jet F)
  {p q r s : F[X]} {x y : F}

def pairs (p q : F[X]) := ∀ n, J.atPair (p.coeff n) (q.coeff n)

lemma pairs_zero : J.pairs 0 0 := by intro i;simp;exact J.zero

lemma pairs_C (e : J.atPair x y) : J.pairs (C x) (C y) := by
  intro i
  cases i with
  | zero => simpa using e
  | succ n => simp;exact J.zero

lemma pairs_X : J.pairs X 0 := by
  intro i
  rw [coeff_X,coeff_zero]
  split
  · exact J.one
  · exact J.zero

lemma pairs_add (a : J.pairs p q) (b : J.pairs r s) : J.pairs (p+r) (q+s) := by
  intro i
  rw [coeff_add,coeff_add]; exact J.add (a i) (b i)

lemma pairs_neg (a : J.pairs p q) : J.pairs (-p) (-q) := by
  intro i
  rw [coeff_neg,coeff_neg]; exact J.neg (a i)

lemma pairs_sub (a : J.pairs p q) (b : J.pairs r s) : J.pairs (p-r) (q-s) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact J.pairs_add a (J.pairs_neg b)

lemma sum_pair {ι : Type*} (l : Finset ι) {f g : ι → F}
    (e : ∀ i, J.atPair (f i) (g i)) : J.atPair (∑ i ∈ l, f i) (∑ i ∈ l, g i) := by
  classical
  induction l using Finset.induction_on with
  | empty => simpa using J.zero
  | @insert a l ne ih =>
    rw [Finset.sum_insert ne, Finset.sum_insert ne]; exact J.add (e a) ih

lemma pairs_mul (a : J.pairs p q) (b : J.pairs r s) : J.pairs (p*r) (q*r+p*s) := by
  intro n
  rw [coeff_add,coeff_mul,coeff_mul,coeff_mul,←Finset.sum_add_distrib]
  exact J.sum_pair _ (fun x => J.mul (a x.1) (b x.2))

lemma pairs_Xpow (n : ℕ) : J.pairs (X^n) 0 := by
  induction n with
  | zero => simpa using J.pairs_C J.one
  | succ n ih => rw [pow_succ];simpa using J.pairs_mul ih J.pairs_X

lemma pairs_diff (a : J.pairs p q) :
    J.pairs (derivative p) (derivative q) := by
  have nat (n : ℕ) : J.atPair (n:F) 0 := by
    induction n with
    | zero => simpa using J.zero
    | succ n ih => rw [Nat.cast_succ];exact J.cadd ih J.one
  intro i
  rw [coeff_derivative,coeff_derivative]
  exact J.right (a _) (J.cadd (nat i) J.one)

lemma pairs_zero_left (a : J.pairs 0 q) : q=0 := by
  ext i
  rw [coeff_zero]
  apply J.atZero
  simpa using a i

def value (x y : F) (p q : F[X]) := q.eval x + (derivative p).eval x*y

lemma value_mul (x y : F) (p q r s : F[X]) :
    value x y (p*r) (q*r+p*s) = value x y p q * r.eval x + p.eval x * value x y r s := by
  simp only [value,derivative_mul,eval_add,eval_mul]
  ring

def Admits (x y : F) := ∀ p q, J.pairs p q → p.eval x=0 → value x y p q=0

def adj (h : J.Admits x y) : Jet F where
  atPair a b := ∃ p q, J.pairs p q ∧ p.eval x=a ∧ value x y p q=b
  one := ⟨_,_,J.pairs_C J.one,by simp,by simp [value]⟩
  add := by
    rintro _ _ _ _ ⟨p,q,a,rfl,rfl⟩ ⟨r,s,b,rfl,rfl⟩
    exact ⟨_,_,J.pairs_add a b,eval_add,by simp [value];ring⟩
  neg := by
    rintro _ _ ⟨p,q,a,rfl,rfl⟩
    exact ⟨_,_,J.pairs_neg a,eval_neg _ _,by simp [value];ring⟩
  mul := by
    rintro _ _ _ _ ⟨p,q,a,rfl,rfl⟩ ⟨r,s,b,rfl,rfl⟩
    exact ⟨_,_,J.pairs_mul a b,eval_mul,value_mul ..⟩
  atZero := by
    rintro _ ⟨p,q,a,e,rfl⟩
    exact h p q a e

lemma extend (h : J.Admits x y) {a b} (e : J.atPair a b) : (J.adj h).atPair a b :=
  ⟨_,_,J.pairs_C e,by simp,by simp [value]⟩

lemma root_pair (h : J.Admits x y) : (J.adj h).atPair x y :=
  ⟨_,_,J.pairs_X,by simp,by simp [value]⟩

lemma free_admit (x y : F)
    (free : ∀ p q, J.pairs p q → p.eval x=0 → p=0) : J.Admits x y := by
  intro p q e z
  obtain rfl := free _ _ e z
  rw [J.pairs_zero_left e]
  simp [value]

end
end Three.Jet
