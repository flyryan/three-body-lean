module

public import LineDigits.Gauge

@[expose] public section
namespace LineDigits
open Polynomial
noncomputable section
variable {R : Type} [CommRing R]


namespace Gauge
variable (v : Gauge R)

lemma norm_mono (n : ℕ) (a : R) : v.norm (monomial n a) = v.wt a := by
  rw [v.over (support_monomial_subset n a),Finset.sum_singleton,coeff_monomial_same]

lemma norm_C (a : R) : v.norm (C a) = v.wt a := v.norm_mono 0 a

lemma norm_one : v.norm 1 = 1 := by simpa only [map_one,v.one] using v.norm_C 1

lemma norm_X : v.norm X = 1 := (v.norm_mono 1 1).trans v.one

lemma norm_sum {α : Type} (s : Finset α) (p : α → R[X]) :
    v.norm (∑ i∈s, p i) ≤ ∑ i∈s,v.norm (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty=> simp [norm_zero]
  | @insert a t h ih=>
    rw [Finset.sum_insert h,Finset.sum_insert h]
    exact (v.norm_add ..).trans (Nat.add_le_add_left ih _)

lemma expand (p : R[X]) : ∑ i∈p.support,monomial i (p.coeff i)=p :=
  sum_monomial_eq _

lemma norm_mono_mul (i : ℕ) (a : R) (p : R[X]) :
    v.norm (monomial i a*p) ≤ v.wt a * v.norm p := by
  conv_lhs => rw [←expand p,Finset.mul_sum]
  rw [v.over (p:=p) (Finset.Subset.refl _),Finset.mul_sum]
  apply (v.norm_sum ..).trans
  exact Finset.sum_le_sum fun j _=>by rw [monomial_mul_monomial,norm_mono];exact v.times _ _

lemma norm_mul (p q : R[X]) : v.norm (p*q) ≤ v.norm p * v.norm q := by
  conv_lhs => rw [←expand p,Finset.sum_mul]
  rw [v.over (p:=p) (Finset.Subset.refl _),Finset.sum_mul]
  apply (v.norm_sum ..).trans
  exact Finset.sum_le_sum fun j _=>v.norm_mono_mul ..

def polynomial : Gauge R[X] where
  wt := v.norm
  zero := v.norm_zero
  one := v.norm_one
  plus := v.norm_add
  times := v.norm_mul
  neg := v.norm_neg
  scalar := v.norm_scalar
  eq_zero _ := v.norm_eq_zero

/-- A multiple of X−b must have height at least b−1 unless it vanishes.
No assumption on the degree is required. -/
theorem detect {p : R[X]} {b : ℕ} (h : p.eval (b:R)=0)
    (w : v.norm p + 1 < b) : p=0 := by
  obtain ⟨q,e⟩:=dvd_iff_isRoot.mpr (show p.IsRoot (b:R) from h)
  have t : (b:R[X])*q=X*q + (-p) := by
    rw [e,map_natCast]
    ring1
  have l:=v.norm_add (X*q) (-p)
  rw [←t,v.norm_scalar,v.norm_neg] at l
  have m:=v.norm_mul X q
  rw [v.norm_X,one_mul] at m
  by_cases z : 0 < v.norm q
  · have d:=Nat.mul_lt_mul_of_pos_right w z
    have a:=Nat.le_mul_of_pos_right (v.norm p) z
    rw [add_mul,one_mul] at d
    omega
  rw [e,v.norm_eq_zero (p:=q) (by omega),mul_zero]

end Gauge

end

end LineDigits
