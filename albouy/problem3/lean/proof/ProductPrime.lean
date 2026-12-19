import HeadForm

/-! Primality for a product level (T-U) S-c and its quadratic
specialization. The only general facts used are the grading, primality
of S, the rank test for T and the separation of the two leading forms. -/
namespace Three
noncomputable section
open MvPolynomial
variable {E : Type} [Field E] {T S : Poly E} {c : E}

lemma product_prime (h : Hom 2 T) (u : T≠0) (k : Hom 2 S) (v : Prime S)
    (r : ¬S∣T) (g : E) (w : c≠0) : Prime ((T-C g)*S-C c) := by
  have d := head_sub_C (show 0<T.totalDegree by rw [hom_deg h u];decide) g
  have e : (T-C g).totalDegree=2 := d.1.trans (hom_deg h u)
  have t : T-C g≠0 := poly_nz (e.symm ▸ (show 0<(2:ℕ) from by decide))
  have b : ((T-C g)*S).totalDegree=4 := by
    rw [totalDegree_mul_of_isDomain t v.ne_zero,e,hom_deg k v.ne_zero]
  have l := head_sub_C (show 0<((T-C g)*S).totalDegree by rw [b];decide) c
  have j : ((T-C g)*S-C c).totalDegree=4 := l.1.trans b
  have a := l.2
  rw [head_mul t v.ne_zero,d.2,hom_head h u,hom_head k v.ne_zero] at a
  apply UniqueFactorizationMonoid.irreducible_iff_prime.mp
  refine ⟨fun z => ?_,?_⟩
  · have q := (isUnit_iff_totalDegree_of_isReduced.mp z).2
    omega
  intro p q f
  have nz := f.symm.trans_ne (poly_nz (show 0<((T-C g)*S-C c).totalDegree by rw [j];decide))
  have np := left_ne_zero_of_mul nz
  have nq := right_ne_zero_of_mul nz
  by_contra! no
  have pc : S∣p*q-C (-c) := by
    rw [←f,map_neg,sub_neg_eq_add,sub_add_cancel]
    exact dvd_mul_left _ _
  have dp := unit_head k v (poly_high np no.1) (neg_ne_zero.mpr w) pc
  rw [mul_comm p q] at pc
  have dq := unit_head k v (poly_high nq no.2) (neg_ne_zero.mpr w) pc
  rw [f,head_mul np nq] at a
  have sq : S*S∣T*S := a ▸ mul_dvd_mul dp dq
  exact r ((mul_dvd_mul_iff_right v.ne_zero).mp sq)

open Classical in
def divisorForm (S : Poly E) (c : E) := if c=0 then 1 else S
def surface (T S : Poly E) (g c : E) := (T-C g)*divisorForm S c-C c

structure RegularPair (T S : Poly E) : Prop where
  kinetic : Hom 2 T
  high (g : E) : Wide (T-C g)
  angular : Hom 2 S
  prime : Prime S
  apart : ¬S∣T

namespace RegularPair
variable (p : RegularPair T S)
include p

lemma t_nz : T≠0 := fun e => p.apart (by rw [e];exact dvd_zero _)

lemma prime_t (g : E) : Prime (T-C g) := (p.high g).prime
  ((totalDegree_sub _ _).trans (max_le p.kinetic.totalDegree_le (by simp)))

lemma t_prime : Prime T := by simpa using p.prime_t 0

lemma prime_surface (g c : E) : Prime (surface T S g c) := by
  by_cases t : c=0
  · simpa [surface,divisorForm,t] using p.prime_t g
  · rw [surface,divisorForm,ite_eq_right t]
    exact product_prime p.kinetic p.t_nz p.angular p.prime p.apart g t

lemma dominant (g c : E) :
    2≤(surface T S g c).totalDegree ∧ headForm (surface T S g c)=T*divisorForm S c := by
  have d := head_sub_C (show 0<T.totalDegree by rw [hom_deg p.kinetic p.t_nz];decide) g
  have e : (T-C g).totalDegree=2 := d.1.trans (hom_deg p.kinetic p.t_nz)
  by_cases t : c=0
  · rw [surface,divisorForm,ite_eq_left t,t,map_zero,mul_one,sub_zero,mul_one,e,d.2,
      hom_head p.kinetic p.t_nz]
    exact ⟨le_rfl,rfl⟩
  rw [surface,divisorForm,ite_eq_right t]
  have u : T-C g≠0 := (p.prime_t g).ne_zero
  have b : ((T-C g)*S).totalDegree=4 := by
    rw [totalDegree_mul_of_isDomain u p.prime.ne_zero,e,hom_deg p.angular p.prime.ne_zero]
  have l := head_sub_C (show 0<((T-C g)*S).totalDegree by rw [b];decide) c
  rw [l.1,b,l.2,head_mul u p.prime.ne_zero,d.2,hom_head p.kinetic p.t_nz,
    hom_head p.angular p.prime.ne_zero]
  exact ⟨by decide,rfl⟩
end RegularPair

lemma surface_unit (T S : Poly E) (g c : E) :
    IsUnit (cut (surface T S g c) (divisorForm S c)) := by
  by_cases t : c=0
  · simp [divisorForm,t]
  let f := cut (surface T S g c)
  have z : f (T-C g)*f (divisorForm S c)=f (C c) := by
    rw [←map_mul,←sub_eq_zero,←map_sub]
    exact cut_self _
  exact isUnit_of_dvd_unit (show f (divisorForm S c)∣f (C c) by rw [←z];exact dvd_mul_left _ _)
    (((isUnit_iff_ne_zero.mpr t).map C).map f)
#print axioms product_prime
end
end Three
