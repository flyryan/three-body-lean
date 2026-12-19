import Vector
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Field.Basic

/-!
# Excluding exceptional quadratics by affine probes

If a hypersurface moves under a coefficient symmetry, the prime and a
conjugate cannot both divide a quadratic admitting a restriction a(s²+t²)
over a field without a square root of −1. This deals with the leading
coefficient and the exceptional double-root case together.
-/
namespace Three
noncomputable section
open MvPolynomial

abbrev Idx := Fin 3 ⊕ Fin 3
abbrev Poly (K : Type*) [CommRing K] := MvPolynomial Idx K

variable {K : Type*} [Field K]
def left (K : Type*) [CommRing K] : V (Poly K) := fun i => X (Sum.inl i)
def right (K : Type*) [CommRing K] : V (Poly K) := fun i => X (Sum.inr i)
def pack {R : Type*} (x y : V R) : Idx → R := Sum.elim x y
def coeffs {R : Type*} [CommRing R] (x : V R) : V (Poly R) := C ∘ x

section Difference
variable {ι : Type*} {P : MvPolynomial ι K}

lemma affine_add (h : P.totalDegree ≤ 1) (a b : ι → K) :
    eval (a+b) P + eval 0 P = eval a P + eval b P := by
  rw [P.as_sum,map_sum,map_sum,map_sum,map_sum,←Finset.sum_add_distrib,
    ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  have he := (le_totalDegree hd).trans h
  rcases le_iff_eq_or_lt.mp he with e | lt
  · obtain ⟨i,rfl⟩ := (Finsupp.sum_eq_one_iff d).mp e
    simp only [eval_monomial]
    simp [Finsupp.prod_single_index, mul_add]
  · have e : (monomial d (P.coeff d) : MvPolynomial ι K).totalDegree=0 :=
      Nat.eq_zero_of_le_zero ((totalDegree_monomial_le _ _).trans (Nat.le_of_lt_succ lt))
    rw [totalDegree_eq_zero_iff_eq_C.mp e]
    simp only [eval_C]

lemma affine_neg (h : P.totalDegree ≤ 1) (a : ι → K) :
    eval (-a) P=2*eval 0 P-eval a P := by
  have h1 := affine_add h a (-a)
  rw [add_neg_cancel] at h1
  linear_combination -h1

def testDisc (P : MvPolynomial ι K) (a b : ι → K) (k : K) : Prop :=
  k ≠ 0 ∧ eval 0 P=0 ∧ eval a P=k ∧ eval (-a) P=k ∧
    eval b P=k ∧ eval (-b) P=k ∧ eval (a+b) P=2*k

def RealRoot (K : Type*) [Field K] := ∀ z : K, z^2 ≠ -1

lemma nonsplit [CharZero K] (nr : RealRoot K) {p q : MvPolynomial ι K}
    (dp : p.totalDegree ≤ 1) (dq : q.totalDegree ≤ 1)
    {a b : ι → K} {k : K} (test : testDisc (p*q) a b k) : False := by
  obtain ⟨nk,f0,fa,fna,fb,fnb,fab⟩ := test
  simp only [map_mul,affine_neg dp,affine_neg dq] at f0 fa fna fb fnb fab
  have formula {r : MvPolynomial ι K} (dr : r.totalDegree ≤ 1) :
      eval (a+b) r=eval a r+eval b r-eval 0 r :=
    eq_sub_of_add_eq (affine_add dr a b)
  rw [formula dp,formula dq] at fab
  let A := eval a p-eval 0 p
  let B := eval b p-eval 0 p
  let C' := eval a q-eval 0 q
  let D := eval b q-eval 0 q
  have n2 : (2:K) ≠ 0 := by norm_num
  have ha : A*C'=k := by
    apply mul_left_cancel₀ n2
    dsimp [A,C']
    linear_combination fa+fna-2*f0
  have hb : B*D=k := by
    apply mul_left_cancel₀ n2
    dsimp [B,D]
    linear_combination fb+fnb-2*f0
  have hc : A*D+B*C'=0 := by
    dsimp [A,B,C',D]
    linear_combination fab-fa-fb+f0
  have nb : B≠0 := left_ne_zero_of_mul (hb.trans_ne nk)
  apply nr (A/B)
  field_simp
  apply mul_left_cancel₀ nk
  linear_combination A*B*hc-B^2*ha-A^2*hb

/-- An irreducible divisor of this quadratic cannot be moved by any
endomorphism fixing the quadratic and preserving constants. -/
lemma unmoved [CharZero K] (nr : RealRoot K) {q : MvPolynomial ι K}
    {a b : ι → K} {k : K} (test : testDisc q a b k) (dq : q.totalDegree ≤ 2)
    {E : Type*} [Field E] (φ : MvPolynomial ι K →+* E) (σ : K →+* K)
    (fixed : MvPolynomial.map σ q=q)
    {p : MvPolynomial ι K} (ker : ∀ r, φ r=0 ↔ p ∣ r) (moved : φ (MvPolynomial.map σ p)≠0) :
    φ q≠0 := by
  intro zero
  have nq : q ≠ 0 := by
    intro bad
    exact test.1 (test.2.2.1.symm.trans (by rw [bad,map_zero]))
  obtain ⟨r,eq⟩ := (ker q).mp zero
  rw [eq] at nq
  have pr := left_ne_zero_of_mul nq
  have rr := right_ne_zero_of_mul nq
  have pzero := (ker p).mpr (dvd_refl p)
  have rzero : φ (MvPolynomial.map σ r)=0 := by
    rw [←fixed,eq,map_mul,map_mul] at zero
    exact (mul_eq_zero.mp zero).resolve_left moved
  have nonconst (f : MvPolynomial ι K) (nf : f ≠ 0)
      (g : MvPolynomial ι K →+* E) (e : g f = 0) : 0 < f.totalDegree := by
    by_contra! d
    have ce := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero d)
    rw [ce] at e
    have en := (g.comp C).injective (show (g.comp C) (f.coeff 0)=(g.comp C) 0 by
      rw [map_zero (g.comp C)];exact e)
    exact nf (by rw [ce,en,map_zero])
  have hp := nonconst p pr φ pzero
  have hr := nonconst r rr (φ.comp (MvPolynomial.map σ)) rzero
  rw [eq,totalDegree_mul_of_isDomain pr rr] at dq
  rw [eq] at test
  exact nonsplit nr (by omega : p.totalDegree ≤ 1) (by omega : r.totalDegree ≤ 1) test

end Difference
end
end Three
