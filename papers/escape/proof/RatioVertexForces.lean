import RatioVertexArms

/-! Translate the original Newton accelerations for each choice of vertex. -/
namespace Three.RatioVertex
noncomputable section
open Three RealPhase RealPhase.Data RealPhase.Data.Restriction Axial RatioNewton
variable {A : Type} [CommRing A] {E : Type} [Field E] {φ : Phase →+* E} {D : E → E}
  {m : Data} {t : Edge} {S : Set Snapshot} {r : Snapshot} {h : ℝ} {ℓ : V ℝ}


set_option maxHeartbeats 450000 in
lemma force (m : Data) (t : Edge) :
    arm t (m.derivative ∘ velocity)=
      lawAt (sc (gm m t)) (sc (gm m (Axial.right t))) (sc (gm m (Axial.left t)))
      (invVar (Axial.left t)) (invVar (Axial.right t)) (invVar t)
      (arm t position) (other t position) ∧
    other t (m.derivative ∘ velocity)=
      lawAt (sc (gm m t)) (sc (gm m (Axial.left t))) (sc (gm m (Axial.right t)))
      (invVar (Axial.right t)) (invVar (Axial.left t)) (invVar t)
      (other t position) (arm t position) := by
  have x:=IsoJets.east m
  have y:=IsoJets.north m
  have z : sides (m.derivative ∘ velocity) .z=
      IsoJets.total m m.leftMass+IsoJets.total m m.rightMass :=
    congrArg₂ (·+·) x y
  cases t <;> constructor <;>
    simp only [arm,other,Axial.left,Axial.right,B,x,y,z,
      reduceCtorEq,ite_false,ite_true] <;>
    funext i <;>
    simp [lawAt,gm,Jacobi.opposite,IsoJets.total,IsoJets.term,
      Data.leftMass,Data.rightMass,sides] <;> ring

lemma entry (m : Data) (t : Edge) :
    0<gm m t := mul_pos m.hG (Axial.positive _ _)

lemma read_force (φ : Phase →+* E) (k u v : ℝ) (i j base : Edge) (X Y : V Phase) :
    φ ∘ lawAt (sc k) (sc u) (sc v) (invVar i) (invVar j) (invVar base) X Y=
    acc (φ (sc k)) (φ (sc u)) (φ (sc v)) (φ (rootVar i)) (φ (rootVar j))
      (φ (rootVar base)) (φ ∘ X) (φ ∘ Y) := by
  funext n
  simp only [Function.comp_apply,lawAt,acc,Pi.sub_apply,Pi.smul_apply,Pi.add_apply,
    smul_eq_mul,map_add,map_mul,map_neg,map_pow,map_sub,Fibre.inverse]

end
end Three.RatioVertex
