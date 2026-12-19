import Dilation
import FiniteFlow

/-! A sequence of independent changes in the integrals. This also
controls the height of any prime carrying the specified constants. -/
namespace Three.RealPhase.Data
noncomputable section
open Symmetry

inductive Cuts (m : Data) : ℕ → Ideal Phase → Ideal Phase → Prop where
  | zero (P J) : Cuts m 0 P J
  | step {P J n D} (d : m.Change D) (tr : Transverse D J)
      {g : Phase} (a : g∈J) (b : D g∉P)
      (rest : Cuts m n (core d.law P) (core d.law J)) : Cuts m (n+1) P J

variable {P J B : Ideal Phase} {m : Data} {n : ℕ}

theorem Cuts.no_extra (c : m.Cuts n P J) : ¬ m.Extra n P J := by
  induction c with
  | zero => exact fun h => h.impossible
  | step d tr a b _ ih => exact fun h => ih (h.lower d tr a b)

theorem Cuts.rank (c : m.Cuts n P J) (p : J.IsPrime) (sub : J≤P) : ↑n ≤ J.height := by
  induction c with
  | zero => simp
  | @step P J n D d tr g a b _ ih =>
    let := p
    let u := core_prime sc d.law p
    have lt := proper_core d.law a (fun v => b (sub v))
    have h := ih u (core_mono d.law sub)
    rw [Nat.cast_add,Nat.cast_one]
    exact le_trans (add_le_add_left h _) (Ideal.height_add_one_le_of_lt_of_isPrime lt)

def Supports (m : Data) (n : ℕ) (P B : Ideal Phase) : Prop :=
  ∀ J : Ideal Phase, B≤J → J≤P → m.Cuts n P J

theorem Supports.minimal (u : m.Supports n P B) (p : P.IsPrime)
    (h : P.height≤↑(n+1)) (j : J.IsPrime) (l : B≤J) (k : J<P) : J∈B.minimalPrimes := by
  let := p
  let := j
  have e := Ideal.height_le_iff.mp h J j k
  rw [Nat.cast_add,Nat.cast_one] at e
  have v : J.height≤↑n := (ENat.lt_add_one_iff (by simp)).mp e
  refine ⟨⟨j,l⟩,?_⟩
  intro I i s
  by_contra ne
  have w := lt_of_le_not_ge s ne
  have r := (u I i.2 (w.le.trans k.le)).rank i.1 (w.le.trans k.le)
  exact (Ideal.height_le_iff.mp v I i.1 w).not_ge r

lemma Supports.independent (u : m.Supports n P B) (p : P.IsPrime) (h : P.height≤↑(n+1))
    (st : m.Invariant P) (j : J.IsPrime) (l : B≤J) (k : J<P) :
    ¬Agrees m.relation.range P J :=
  fun e => (u J l k.le).no_extra ⟨p,j,k,h,st,e⟩

/-- One polynomial can be chosen to avoid every lower component of
the specified level that contains this divisor. -/
theorem Supports.polynomial {R : Type} [CommRing R] (u : m.Supports n P B)
    (p : P.IsPrime) (h : P.height≤↑(n+1)) (st : m.Invariant P)
    (le : B≤P) (above : ∃ J : Ideal Phase, J.IsPrime ∧ B≤J ∧ J<P)
    (φ : R →+* Phase)
    (reads : ∀ J : Ideal Phase, B≤J → J<P → P.comap φ≤J.comap φ → Agrees m.relation.range P J) :
    ∃ F, F≠0 ∧ φ F∈P ∧ (∀ J : Ideal Phase, J.IsPrime → B≤J → J<P → φ F∉J) ∧
      P∈(B ⊔ Ideal.span {φ F}).minimalPrimes := by
  classical
  let := phase_noetherian
  let A := {J : Ideal Phase | J.IsPrime ∧ B≤J ∧ J<P}
  have finite : A.Finite := (Ideal.finite_minimalPrimes_of_isNoetherianRing _ B).subset
    (fun _ a => u.minimal p h a.1 a.2.1 a.2.2)
  have prime (I) (a : I∈A) (_ : I≠P) (_ : I≠P) : (I.comap φ).IsPrime := by
    let := a.1
    exact Ideal.comap_isPrime φ I
  have no : ¬(P.comap φ : Set R) ⊆ ⋃ I∈A, (I.comap φ : Set R) := by
    intro s
    obtain ⟨I,i,k⟩ := (Ideal.subset_union_prime_finite finite P P prime).mp s
    exact u.independent p h st i.1 i.2.1 i.2.2 (reads I i.2.1 i.2.2 k)
  obtain ⟨F,a,b⟩ := Set.not_subset.mp no
  have avoid (I : Ideal Phase) (i : I.IsPrime) (l : B≤I) (k : I<P) : φ F∉I :=
    fun e => b (Set.mem_biUnion (x:=I) (show I∈A from ⟨i,l,k⟩) (show F∈I.comap φ from e))
  obtain ⟨J,j,r,s⟩ := above
  refine ⟨F,fun e => avoid J j r s (by rw [e,map_zero];exact J.zero_mem),a,avoid,
    ⟨p,sup_le le ((P.span_singleton_le_iff_mem).mpr a)⟩,?_⟩
  intro I i l
  by_contra e
  have t := sup_le_iff.mp i.2
  exact avoid I i.1 t.1 (lt_of_le_not_ge l e) (I.span_singleton_le_iff_mem.mp t.2)

#print axioms Supports.polynomial
end
end Three.RealPhase.Data
