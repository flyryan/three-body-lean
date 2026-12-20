import CircleIdentities

/-! A displacement that preserves the three edge lengths to first order is an infinitesimal rotation. -/
namespace Three.Circle
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H : Idx → E}
variable {n o p : V E}


lemma rotate (q : Ruler.x Q ×₃ Ruler.y Q≠0) (u : rates Q R=0) :
    ∃ o : V E, R=rotor o Q := by
  have x : Ruler.x Q ⋆₃ Ruler.x R=0 := rates_zero.mp u .x
  have y : Ruler.y Q ⋆₃ Ruler.y R=0 := rates_zero.mp u .y
  have z : (Ruler.x Q+Ruler.y Q) ⋆₃ (Ruler.x R+Ruler.y R)=0 := rates_zero.mp u .z
  rw [add_dot,dot_add,dot_add,x,y,zero_add,add_zero,add_comm] at z
  have l : Ruler.x Q≠0 := fun w => q (by rw [w,zero_cross])
  obtain ⟨p,a,b⟩ := angular_covector (Umbilic.pos l).ne' (det_pos q).ne' x y z
  have i (X : V E) : X ×₃ p=(-p) ×₃ X := by
    rw [←neg_one_smul E p,scaled_cross,neg_one_smul,cross_flip X p]
  refine ⟨-p,?_⟩
  funext j
  rcases j with j|j
  · exact congrFun (a.trans (i _)) j
  exact congrFun (b.trans (i _)) j

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma frozen (Q : Idx → E) (o : V E) : rates Q (rotor o Q)=0 := by
  apply rates_zero.mpr
  intro i
  rw [rotor_edge,dot_comm,cross_dot_r]

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma spin_rotor (m : Data) (g : ℝ →+* E) (q : Sphere.Flat n Q) (Y : Idx → E) :
    Sphere.spin m g Q (rotor n Y)=Oval.weight m g Q Y • n := by
  have z (i : Edge) : B i Q ×₃ B i (rotor n Y)=(B i Q ⋆₃ B i Y) • n := by
    rw [rotor_edge,double_cross,dot_comm (B i Q) n,q.side,zero_smul,sub_zero]
  change g (m.m₁*m.m₂) • (B .x Q ×₃ B .x (rotor n Y))+
    g (m.m₂*m.m₃) • (B .y Q ×₃ B .y (rotor n Y))+
    g (m.m₁*m.m₃) • (B .z Q ×₃ B .z (rotor n Y))=_
  rw [z,z,z,smul_smul,smul_smul,smul_smul,←add_smul,←add_smul]
  rfl

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma rotation_work (m : Data) (g : ℝ →+* E) (o : V E) (Q U : Idx → E) :
    Oval.weight m g (rotor o Q) U=o ⋆₃ Sphere.spin m g Q U := by
  rw [Sphere.spin,Ruler.rot,dot_add,dot_add,dot_mul,dot_mul,dot_mul,dot_cycle,dot_cycle,dot_cycle,
    Oval.weight,rotor_edge,rotor_edge,rotor_edge]
  rfl

end
end Three.Circle
