import GramFinal
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! Counting independent measurements. A strict descent of primes adds
one free coordinate to any measurements independent modulo the larger
prime. This uses the lowest nonzero coefficient. -/
namespace Three.Radial
noncomputable section
open MvPolynomial

variable {A ι : Type} [CommRing A] {c : ℝ →+* A} {P Q : Ideal A} {v : ι → A}
  {f : A} {D : A → A}

def Free (c : ℝ →+* A) (P : Ideal A) (v : ι → A) : Prop :=
  ∀ g : MvPolynomial ι ℝ, eval₂Hom c v g∈P → g=0

def cons (f : A) (v : ι → A) (i : Option ι) : A := i.elim f v

lemma encode (c : ℝ →+* A) (v : ι → A) (f : A) (p : MvPolynomial (Option ι) ℝ) :
    eval₂Hom c (cons f v) p =
      Polynomial.eval₂ (eval₂Hom c v) f (optionEquivLeft ℝ ι p) := by
  have z : eval₂Hom c (cons f v)=
      (Polynomial.eval₂RingHom (eval₂Hom c v) f).comp (optionEquivLeft ℝ ι).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro t
      change eval₂Hom c (cons f v) (C t)=
        Polynomial.eval₂ (eval₂Hom c v) f (optionEquivLeft ℝ ι (C t))
      rw [eval₂Hom_C,optionEquivLeft_C,Polynomial.eval₂_C,eval₂Hom_C]
    rintro (_|i)
    · change eval₂Hom c (cons f v) (X none)=
        Polynomial.eval₂ (eval₂Hom c v) f (optionEquivLeft ℝ ι (X none))
      rw [eval₂Hom_X',optionEquivLeft_X_none,Polynomial.eval₂_X];rfl
    change eval₂Hom c (cons f v) (X (some i))=
        Polynomial.eval₂ (eval₂Hom c v) f (optionEquivLeft ℝ ι (X (some i)))
    rw [eval₂Hom_X',optionEquivLeft_X_some,Polynomial.eval₂_C,eval₂Hom_X'];rfl
  exact DFunLike.congr_fun z p

lemma cons_free (u : ∀ p : Polynomial (MvPolynomial ι ℝ),
    Polynomial.eval₂ (eval₂Hom c v) f p∈P → p=0) : Free c P (cons f v) := by
  intro g k
  apply (optionEquivLeft ℝ ι).injective
  rw [map_zero]
  apply u
  rwa [←encode]

lemma lift (q : Q.IsPrime) (i : Q≤P) (a : f∈P) (n : f∉Q) (u : Free c P v) :
    Free c Q (cons f v) := by
  apply cons_free
  intro g h
  by_contra z
  induction y : g.natDegree using Nat.strong_induction_on generalizing g with
  | ind k ih =>
    have b := Ideal.Quotient.eq_zero_iff_mem.mpr (i h)
    rw [Polynomial.hom_eval₂,Ideal.Quotient.eq_zero_iff_mem.mpr a,Polynomial.eval₂_at_zero,
      RingHom.comp_apply] at b
    obtain ⟨p,e⟩ := Polynomial.X_dvd_iff.mpr (u _ (Ideal.Quotient.eq_zero_iff_mem.mp b))
    have t : p≠0 := fun t => z (by rw [e,t,mul_zero])
    rw [e,Polynomial.eval₂_mul,Polynomial.eval₂_X] at h
    rw [e,Polynomial.natDegree_X_mul t] at y
    exact ih _ (Nat.lt_succ_self _ |>.trans_eq y) p ((q.mem_or_mem h).resolve_left n) t rfl

end
end Three.Radial
