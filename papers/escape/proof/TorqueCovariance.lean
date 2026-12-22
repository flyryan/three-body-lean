import TorqueRotate

/-! The relative force matrix commutes with a common infinitesimal rotation of both columns. -/
namespace Three.Torque
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round
variable {E : Type} [Field E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H C P N : Idx → E}
  {o : V E} {L I : E → E} {k s z : E}


lemma transformed (m : Data) (g : ℝ →+* E) (f : Edge → E)
    (o : V E) (Q : Idx → E) (z : E) :
    Rigidity.pull m g f (Q+z • rotor o Q)=
      Rigidity.pull m g f Q+z • rotor o (Rigidity.pull m g f Q) := by
  have i (a b : E) (x y : V E) :
      a • (x+z • (o ×₃ x))+b • (y+z • (o ×₃ y))=
      (a • x+b • y)+z • (o ×₃ (a • x+b • y)) := by
    rw [cross_sum,cross_scaled,cross_scaled,smul_add z,smul_add a,smul_add b,
      smul_comm z a,smul_comm z b]
    abel
  funext j
  rcases j with j|j
  · exact congrFun (i (aa m g f) (ab m g f) (Ruler.x Q) (Ruler.y Q)) j
  exact congrFun (i (ba m g f) (bb m g f) (Ruler.x Q) (Ruler.y Q)) j

lemma covariance [LinearOrder E] [IsStrictOrderedRing E] {f r : Edge → E}
    (p : Rigidity.Newton m g Q r f) (d : Delta g D) (e : D ∘ Q=Q+z • rotor o Q) :
    D ∘ Rigidity.pull m g f Q=
      (-(2:E)) • Rigidity.pull m g f Q+z • rotor o (Rigidity.pull m g f Q) := by
  have l : D ∘ f=(-(3:E)) • f := by
    funext i
    change D (f i)= -(3:E)*f i
    have j : B i (Q+z • rotor o Q)=B i Q+z • B i (rotor o Q) := by
      rw [show B i (Q+z • rotor o Q)=B i Q+B i (z • rotor o Q) from Axial.add i false _ _,
        show B i (z • rotor o Q)=z • B i (rotor o Q) from Axial.scale z i false _]
    rw [p.rate d e i,j,rotor_edge,Rigidity.radial,dot_add,dot_mul,dot_comm _ (o ×₃ _),
      cross_dot_r,mul_zero,add_zero,div_self (p.distinct i),mul_one]
  have s := Rigidity.pull_pair m g f (-(3:E)) 0 f Q
  rw [zero_smul,zero_smul,add_zero,add_zero] at s
  rw [change_pull m d,l,e,s,transformed]
  funext j
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

end
end Three.Torque
