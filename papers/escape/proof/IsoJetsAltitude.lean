import IsoJetsMixed

/-! Acceleration of the doubled altitude, including unequal masses. -/
namespace Three.IsoJets
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Symmetry
variable {A : Type} [CommRing A] {D : A → A} {P : Ideal A} {n : ℕ} {x y : A}


variable {R : Type} [CommRing R] {m : Data} {t : Edge}

set_option maxHeartbeats 1500000 in
theorem height (m : Data) {φ : Phase →+* R}
    (b : φ (invVar (Axial.left t))=φ (invVar (Axial.right t))) :
    φ ∘ Axial.H t (m.derivative ∘ velocity)=
      φ (straight m t) • (φ ∘ Axial.H t position)+φ (mixed m t) • (φ ∘ B t position) := by
  funext i
  cases t <;>
    simp only [Axial.H,east,north,Axial.left,Axial.right] at b ⊢ <;>
    simp only [total,term,B,sides,straight,mixed,Data.leftMass,Data.rightMass,first,second,apex,
      twin,Axial.left,Axial.right,Jacobi.opposite,reduceCtorEq,↓reduceIte,Function.comp_apply,
      Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,map_mul,map_sub,map_add,map_neg,
      map_pow,b] <;> ring

lemma equal_masses (b : twin m t=Jacobi.opposite m (Axial.right t)) :
    first m t=second m t := by simp only [first,second,b,ite_self]

theorem unmixed (a : twin m t=Jacobi.opposite m (Axial.right t)) {φ : Phase →+* R}
    (b : φ (invVar (Axial.left t))=φ (invVar (Axial.right t))) :
    φ ∘ Axial.H t (m.derivative ∘ velocity)=φ (straight m t) • (φ ∘ Axial.H t position) := by
  rw [height m b,mixed,equal_masses a,sub_self,mul_zero,zero_mul,map_zero,zero_smul,add_zero]

end
end Three.IsoJets
