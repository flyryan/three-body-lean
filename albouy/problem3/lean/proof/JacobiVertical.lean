import JacobiSample

/-! A Cartesian velocity coordinate without an equation over positions gives
a derivation changing that velocity and keeping the positions fixed. -/
namespace Three.Jacobi
noncomputable section
open Umbilic RealPhase RealPhase.Fibre
variable {E : Type} [Field E] {m : Data} {h : ℝ} {S : Set Snapshot} {φ : Phase →+* E}

open RealPhase.Data RealPhase.Data.Restriction

lemma fresh [CharZero E] {A : Type} [CommRing A] (j : A →+* E) (x : E)
    (w : ∀ f : Polynomial A, Polynomial.eval₂ j x f=0 → f.map j=0) :
    ∃ D : E → E, Law D ∧ (∀ a, D (j a)=0) ∧ D x=1 := by
  let T := Jet.fixed j.range
  have t : T.Admits x 1 := by
    apply T.free_admit
    intro p _ u e
    have h : p∈Polynomial.lifts j :=
      (Polynomial.lifts_iff_coeff_lifts p).mpr fun i => (u i).1
    obtain ⟨f,rfl⟩ := (Polynomial.mem_lifts p).mp h
    rw [Polynomial.eval_map] at e
    exact w f e
  obtain ⟨D,d,r⟩ := (T.adj t).total
  exact ⟨D,d,fun a => r _ _ (T.extend t ⟨⟨a,rfl⟩,rfl⟩),r _ _ (T.root_pair t)⟩

lemma read_rate {i : Idx} (v : ∀ r∈S, m.Valid r) (k : RingHom.ker φ=equationsOf S)
    (t : ¬rateEquation S i) (f : Polynomial R)
    (e : Polynomial.eval₂ (φ.comp embedQ) (φ (velocity i)) f=0) :
    f.map (φ.comp embedQ)=0 := by
  have z : Polynomial.eval₂ embedQ (velocity i) f∈equationsOf S := by
    rw [←k,RingHom.mem_ker,Polynomial.hom_eval₂]
    exact e
  by_contra q
  apply t
  refine ⟨f,?_,?_⟩
  · by_contra! b
    apply q
    ext j
    rw [Polynomial.coeff_map,Polynomial.coeff_zero,RingHom.comp_apply,←RingHom.mem_ker,k]
    have u := b j
    rw [Tilt.proj_eq v] at u
    exact u
  intro r l
  have a := z _ (Set.mem_image_of_mem relative l)
  have j : (observe (relative r)).comp embedQ=MvPolynomial.eval r.1.pair :=
    RingHom.ext (applyQ (v r l))
  have u : observe (relative r) (velocity i)=r.2.pair i := by
    change sample r.1.pair r.2.pair _=_
    rw [sample_eq (r.1.admissible.mpr (v r l).1),velocity,at_X]
  rw [Polynomial.hom_eval₂,j,u] at a
  exact a

theorem vertical [CharZero E] (v : ∀ r∈S, m.Valid r) (k : RingHom.ker φ=equationsOf S)
    (t : ¬algebraicRates S) :
    ∃ Z, Law Z ∧ Fibre.Fixes φ Z ∧ ¬∀ i, Z (φ (velocity i))=0 := by
  obtain ⟨i,b⟩ := not_forall.mp t
  obtain ⟨Z,z,J,u⟩ := fresh _ _ (read_rate v k b)
  refine ⟨Z,z,(fixes_iff z).mpr ⟨fun r => J (MvPolynomial.C r),
    fun j => J (MvPolynomial.X j)⟩,fun e => one_ne_zero (u.symm.trans (e i))⟩

end
end Three.Jacobi
