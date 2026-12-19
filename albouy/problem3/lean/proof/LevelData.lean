import Cuts

/-! The relation found by a height argument can be written in just
the quantities that have not been prescribed. We use no primeness
hypothesis on the level ideal itself. -/
namespace Three.RealPhase.Data
noncomputable section
open Symmetry MvPolynomial
variable {m : Data} {P J B : Ideal Phase} {n : ℕ}

/-- A single polynomial cuts the target component and does not
vanish identically on any larger component of the given level through it. -/
def ByEquation {R : Type} [CommRing R] (φ : R →+* Phase) (P B : Ideal Phase) : Prop :=
  ∃ F, F≠0 ∧ φ F∈P ∧ (∀ J : Ideal Phase, J.IsPrime → B≤J → J<P → φ F∉J) ∧
    P∈(B ⊔ Ideal.span {φ F}).minimalPrimes

lemma lower_prime {T : Set Phase} (p : P.IsPrime) (h : T.encard<P.height)
    (sub : Ideal.span T≤P) :
    ∃ J : Ideal Phase, J.IsPrime ∧ Ideal.span T≤J ∧ J<P := by
  let := phase_noetherian
  by_contra no
  apply h.not_ge
  apply Ideal.height_le_encard_of_mem_minimalPrimes_span
  exact ⟨⟨p,sub⟩,fun I i s => Classical.byContradiction fun g => no ⟨I,i.1,i.2,lt_of_le_not_ge s g⟩⟩

lemma height_above {T : Set Phase} (p : P.IsPrime) (h : P.height=↑(n+1))
    (sub : Ideal.span T≤P) (count : T.encard≤↑n) :
    ∃ J : Ideal Phase, J.IsPrime ∧ Ideal.span T≤J ∧ J<P :=
  lower_prime p (lt_of_le_of_lt count (by rw [h];exact ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self n))) sub

lemma stable_level {T : Set Phase} (s : T⊆m.relation.range) :
    m.Invariant (Ideal.span T) := by
  let A := Ideal.span T
  let K : Ideal Phase :=
    { carrier := {x | x∈A ∧ m.derivative x∈A}
      zero_mem' := ⟨A.zero_mem,by rw [m.law.zero];exact A.zero_mem⟩
      add_mem' := by
        rintro a b ⟨i,u⟩ ⟨j,v⟩
        exact ⟨A.add_mem i j,by rw [m.law.add];exact A.add_mem u v⟩
      smul_mem' := by
        rintro a b ⟨i,u⟩
        refine ⟨A.smul_mem a i,?_⟩
        change m.derivative (a*b)∈A
        rw [prodD m.law]
        exact A.add_mem (A.mul_mem_left _ i) (A.mul_mem_left _ u) }
  have l : A≤K := by
    apply Ideal.span_le.mpr
    intro f h
    refine ⟨Ideal.subset_span h,?_⟩
    obtain ⟨F,rfl⟩ := s h
    rw [m.constant_relation]
    exact A.zero_mem
  exact fun _ h => (l h).2

theorem ByEquation.invariant {R : Type} [CommRing R] {φ : R →+* Phase} {T : Set Phase}
    (u : ByEquation φ P (Ideal.span T)) (s : T⊆m.relation.range)
    (v : ∀ F, φ F∈m.relation.range) : m.Invariant P := by
  obtain ⟨F,_,_,_,k⟩ := u
  rw [sup_comm,←Ideal.span_insert] at k
  exact stable_prime sc m.law (stable_level (Set.insert_subset (v F) s)) k

/-- A generator can be read on the level using the smaller list of observables. -/
def Reads {R : Type} [CommRing R] (φ : R →+* Phase) (J : Ideal Phase) (x : Phase) : Prop :=
  ∃ y, x-φ y∈J

namespace Reads
variable {R : Type} [CommRing R] {φ : R →+* Phase} {x y : Phase}

lemma exact_value (z) : Reads φ J (φ z) := ⟨z,by rw [sub_self];exact J.zero_mem⟩
lemma add (a : Reads φ J x) (b : Reads φ J y) : Reads φ J (x+y) := by
  obtain ⟨r,u⟩ := a
  obtain ⟨t,v⟩ := b
  exact ⟨r+t,by rw [map_add,add_sub_add_comm];exact J.add_mem u v⟩
lemma mul (a : Reads φ J x) (b : Reads φ J y) : Reads φ J (x*y) := by
  obtain ⟨r,u⟩ := a
  obtain ⟨t,v⟩ := b
  refine ⟨r*t,?_⟩
  rw [map_mul,show x*y-φ r*φ t=(x-φ r)*y+φ r*(y-φ t) by ring]
  exact J.add_mem (J.mul_mem_right _ u) (J.mul_mem_left _ v)

lemma all (c : ∀ r, Reads φ J (sc r)) (h : Reads φ J m.H)
    (l : ∀ i, Reads φ J (m.L i)) (F) : Reads φ J (m.relation F) := by
  induction F using MvPolynomial.induction_on with
  | C r => rw [m.rel_C];exact c r
  | add f g u v => rw [map_add];exact u.add v
  | mul_X f i u =>
    rw [map_mul]
    apply u.mul
    cases i with
    | none => rwa [m.rel_H]
    | some i => rw [m.rel_L];exact l i

lemma agrees (s : J≤P) (sub : P.comap φ≤J.comap φ)
    (c : ∀ r, Reads φ J (sc r)) (h : Reads φ J m.H)
    (l : ∀ i, Reads φ J (m.L i)) : Agrees m.relation.range P J := by
  rintro _ ⟨F,rfl⟩ a
  obtain ⟨y,u⟩ := all c h l F
  have b : φ y∈P := by simpa using P.sub_mem a (s u)
  have e : φ y∈J := sub (show y∈P.comap φ from b)
  simpa using J.add_mem u e

end Reads

theorem Supports.classify {R : Type} [CommRing R] {φ : R →+* Phase} {T : Set Phase}
    (u : m.Supports n P (Ideal.span T))
    (p : P.IsPrime) (h : P.height=↑(n+1)) (le : Ideal.span T≤P) (count : T.encard≤↑n)
    (s : T⊆m.relation.range) (v : ∀ F, φ F∈m.relation.range)
    (c : ∀ r, Reads φ (Ideal.span T) (sc r)) (a : Reads φ (Ideal.span T) m.H)
    (b : ∀ i, Reads φ (Ideal.span T) (m.L i)) :
    m.Invariant P ↔ ByEquation φ P (Ideal.span T) := by
  refine ⟨fun st => u.polynomial p h.le st le (height_above p h le count) φ ?_,
    fun k => k.invariant s v⟩
  intro J l k sub
  have r {x} (z : Reads φ (Ideal.span T) x) : Reads φ J x := by
    obtain ⟨y,t⟩ := z
    exact ⟨y,l t⟩
  exact Reads.agrees k.le sub (fun x => r (c x)) (r a) (fun i => r (b i))

end
end Three.RealPhase.Data
