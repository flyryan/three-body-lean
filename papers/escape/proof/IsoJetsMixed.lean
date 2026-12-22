import IsoJetsForces

/-! The extra axial force from unequal end masses, with every choice of base. -/
namespace Three.IsoJets
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Symmetry
variable {A : Type} [CommRing A] {D : A → A} {P : Ideal A} {n : ℕ} {x y : A}


variable {R : Type} [CommRing R] {m : Data} {t : Edge}

def first (m : Data) (t : Edge) :=
  if t=.z then Jacobi.opposite m (Axial.right t) else twin m t

def second (m : Data) (t : Edge) :=
  if t=.z then twin m t else Jacobi.opposite m (Axial.right t)

def baseForce (m : Data) (t : Edge) : Phase :=
  -sc m.G*((sc (first m t)+sc (second m t))*invVar t^3+
    sc (apex m t)*invVar (Axial.left t)^3)

def straight (m : Data) (t : Edge) : Phase :=
  -sc m.G*(sc (first m t)+sc (second m t)+sc (apex m t))*invVar (Axial.left t)^3

def mixed (m : Data) (t : Edge) : Phase :=
  sc m.G*(sc (first m t)-sc (second m t))*(invVar t^3-invVar (Axial.left t)^3)

lemma sumEdge : sides (m.derivative ∘ velocity) .z =
    total m m.leftMass+total m m.rightMass := by
  rw [←east,←north]; rfl

set_option maxHeartbeats 1200000 in
theorem base (m : Data) {φ : Phase →+* R}
    (b : φ (invVar (Axial.left t))=φ (invVar (Axial.right t))) :
    φ ∘ B t (m.derivative ∘ velocity)=φ (baseForce m t) • (φ ∘ B t position) := by
  funext i
  cases t <;>
    simp only [B,east,north,sumEdge,Axial.left,Axial.right] at b ⊢ <;>
    simp only [total,term,sides,baseForce,Data.leftMass,Data.rightMass,first,second,apex,
      twin,Axial.left,Axial.right,Jacobi.opposite,reduceCtorEq,↓reduceIte,Function.comp_apply,
      Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,map_mul,map_add,map_neg,map_pow,b] <;> ring

end
end Three.IsoJets
