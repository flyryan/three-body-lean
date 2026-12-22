import IsoCartesianFactors

/-! Map the two equal lengths, accelerations and all four measured vectors into one field. -/
namespace Three.IsoCartesian
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace RealPhase.Fibre Axial IsoSample
variable {E : Type} [Field E] {φ : Phase →+* E} {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
  {t : Edge} {F : E → E} {r : Snapshot}


def sameSide (φ : Phase →+* E) (t : Edge) :=
  φ (rootVar (Axial.left t))=φ (rootVar (Axial.right t))

lemma zero_of_same (e : sameSide φ t) : φ (B t position ⋆₃ Axial.H t position)=0 := by
  have a:=congrArg φ (IsoJets.norm_difference t)
  rw [map_sub,map_pow,map_pow,show φ (rootVar (Axial.left t))=_ from e,sub_self] at a
  split at a
  · exact a.symm
  rw [map_neg] at a
  exact neg_eq_zero.mp a.symm

lemma length_of_same (e : sameSide φ t) :
    base φ t^2+(φ ∘ Axial.H t position) ⋆₃ (φ ∘ Axial.H t position)=4*side φ t^2 := by
  have k : φ ∘ Axial.H t position=Axial.H t (φ ∘ position) := Axial.hom φ t true position
  have u:=parallelogram (φ ∘ position) t
  rw [←Place.base2,←Place.base2,←Place.base2,show φ (rootVar (Axial.left t))=_ from e] at u
  rw [k,side,show φ (rootVar (Axial.left t))=_ from e,base]
  linear_combination u

def shape (m : Data) (t : Edge) (φ : Phase →+* E) (F : E → E) :=
  IsoTurn.Frame F (φ ∘ B t position) (φ ∘ Axial.H t position)
    (φ ∘ B t velocity) (φ ∘ Axial.H t velocity)
    (φ (IsoJets.baseForce m t)) (φ (IsoJets.straight m t))
    (scalar φ (delta m t)) (base φ t)

lemma fixed (u : ∀ f,F (φ f)=φ (m.derivative f)) (a : ℝ) : F (scalar φ a)=0 := by
  rw [scalar,RingHom.comp_apply,u,show m.derivative (sc a)=0 from m.Dconst a,map_zero]

theorem realize (d : Law F) (u : ∀ f,F (φ f)=φ (m.derivative f)) (e : sameSide φ t) :
    shape m t φ F := by
  have i : φ (invVar (Axial.left t))=φ (invVar (Axial.right t)):=IsoJets.reciprocal φ e
  have a (v : V Phase) : F ∘ (φ ∘ v)=φ ∘ (m.derivative ∘ v):=funext fun _=>u _
  have b : m.derivative ∘ position=velocity:=funext m.Dq
  refine ⟨d,?_,?_,?_,?_,fixed u _,?_,?_,Place.radius φ t⟩
  · rw [a,IsoJets.stepB,b]
  · rw [a,IsoJets.stepH,b]
  · rw [a,IsoJets.stepB,IsoJets.base m i]
  · rw [a,IsoJets.stepH,IsoJets.height m i,cross_term]
  · rw [←map_dot];exact zero_of_same e
  · rw [show φ ∘ B t position=B t (φ ∘ position) from Axial.hom φ t false position]
    exact size φ t

end
end Three.IsoCartesian
