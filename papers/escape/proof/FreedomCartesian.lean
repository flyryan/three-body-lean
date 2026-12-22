import FreedomAlgebraic

/-! Recover the ordinary real position and velocity equations on
every snapshot from the two-stage polynomial ring. -/
namespace Three.RealPhase.Data.Freedom
noncomputable section
open Restriction MvPolynomial Tilt

def equations (S : Set Snapshot) : Ideal Cartesian :=
  (cartEquations S).comap Tilt.split.symm.toRingHom

lemma read (r : Snapshot) :
    (eval₂Hom (eval r.1.pair) r.2.pair).comp Tilt.split.toRingHom=eval (cartVars r) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    change eval₂Hom (eval r.1.pair) r.2.pair (Tilt.split (C c))=_
    rw [sumAlgEquiv_C_inl,eval₂Hom_C,eval_C,eval_C]
  rintro (i|i)
  · change eval₂Hom (eval r.1.pair) r.2.pair (Tilt.split (X (Sum.inl i)))=_
    rw [sumAlgEquiv_X_inl,eval₂Hom_X',eval_X];rfl
  change eval₂Hom (eval r.1.pair) r.2.pair (Tilt.split (X (Sum.inr i)))=_
  rw [sumAlgEquiv_X_inr,eval₂Hom_C,eval_X,eval_X];rfl

lemma mem {S : Set Snapshot} {f : Cartesian} : f∈equations S ↔
    ∀ r∈S, eval₂Hom (eval r.1.pair) r.2.pair f=0 := by
  change (∀ r∈S, eval (cartVars r) (Tilt.split.symm f)=0) ↔ _
  have e (r : Snapshot) : eval (cartVars r) (Tilt.split.symm f)=eval₂Hom (eval r.1.pair) r.2.pair f := by
    rw [←read,RingHom.comp_apply]
    change eval₂Hom _ _ (Tilt.split (Tilt.split.symm f))=_
    rw [AlgEquiv.apply_symm_apply]
  simp_rw [e]

lemma positions (S : Set Snapshot) : base (equations S)=positionEquations S := by
  ext x
  change C x∈equations S ↔ ∀ r∈S, eval r.1.pair x=0
  simp only [mem,eval₂Hom_C]

lemma counted (S : Set Snapshot) : (equations S).height=(cartEquations S).height :=
  Tilt.split.symm.toRingEquiv.height_comap _

lemma valid {S : Set Snapshot} (p : (cartEquations S).IsPrime) : (equations S).IsPrime :=
  Ideal.comap_isPrime _ _

theorem fibre_height {S : Set Snapshot} (p : (cartEquations S).IsPrime) :
    (cartEquations S).height=(positionEquations S).height+(fibre (equations S)).height := by
  rw [←counted,exact_height (valid p),←positions]

theorem bound {S : Set Snapshot} (p : (cartEquations S).IsPrime) :
    (cartEquations S).height≤(positionEquations S).height+6 := by
  rw [fibre_height p]
  exact add_le_add_right (at_most (valid p)) _

end
end Three.RealPhase.Data.Freedom
