import FibreChain

/-! A prime contracting trivially to the position algebra with
two independent velocity changes has height at most four. -/
namespace Three.RealPhase.Fibre
noncomputable section
open MvPolynomial
variable {E : Type} [Field E] {φ : Phase →+* E} {A B : E → E}
   {P Q : Ideal Phase} {I : Finset Idx} {S : Subring Phase}

lemma Chart.bound (h : Chart P I S) (p : P.IsPrime) :
    P.height ≤ ↑(6-I.card) := by
  induction z : 6-I.card using Nat.strong_induction_on generalizing P I S with
  | ind n ih =>
    apply Ideal.height_le_iff.mpr
    intro Q q w
    obtain ⟨i,b,t⟩ := h.lift q w
    have k : (insert i I).card≤6 := by
      simpa [Idx] using Finset.card_le_univ (insert i I)
    have d : 6-(insert i I).card<n := by
      rw [Finset.card_insert_of_notMem b] at k ⊢
      omega
    exact (ih _ d t q rfl).trans_lt (Nat.cast_lt.mpr d)

def Measured (φ : Phase →+* E) (x : E) : Prop :=
  ∀ Z, Law Z → Fixes φ Z → (∀ i, Z (φ (velocity i))=0) → Z x=0

lemma Measured.detect {x} (h : Measured φ x) (d : Law A) (f : Fixes φ A)
    (n : A x≠0) : ∃ i, A (φ (velocity i))≠0 := by
  by_contra! t
  exact n (h A d f t)

theorem two (h : Horizontal (RingHom.ker φ)) {u v}
    (a : Measured φ u) (b : Measured φ v)
    (d : Law A) (l : Fixes φ A) (x : A u=1) (y : A v=0)
    (e : Law B) (m : Fixes φ B) (w : B v=1) :
    (RingHom.ker φ).height ≤ 4 := by
  obtain ⟨i,n⟩ := a.detect d l (ne_of_eq_of_ne x one_ne_zero)
  have r := (initial h).add d (by rintro _ ⟨z,rfl⟩;exact l z) n
  let t := φ (velocity i)
  let D := fun z => A t*B z-B t*A z
  have g : Law D := (e.scale _).minus (d.scale _)
  have f : Fixes φ D := by intro z;simp [D,l z,m z]
  obtain ⟨j,k⟩ := b.detect g f (by
    rw [show D v=A t*B v-B t*A v from rfl,y,w,mul_one,mul_zero,sub_zero]
    exact n)
  have c := r.2.add g (fixes_next g (by rintro _ ⟨z,rfl⟩;exact f z)
    (by dsimp [D,t];ring)) k
  have m := c.2.bound (RingHom.ker_isPrime φ)
  rw [Finset.card_insert_of_notMem c.1,Finset.card_insert_of_notMem r.1,Finset.card_empty] at m
  simpa using m

end
end Three.RealPhase.Fibre
