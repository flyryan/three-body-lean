import AspectGram

/-! The two polynomial tests agree with the actual projected force on a normalized triangle. -/
namespace Three.Aspect
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque
variable {E : Type} [Field E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H C P N : Idx → E}
  {o : V E} {L I : E → E} {k s z : E} {r f : Edge → E}


lemma sizes {u v : E} (p : Model Q u v) (m : Data) (g : ℝ →+* E) (a : E) :
    Oval.weight m g Q Q=size2 m g u v ∧
    2*a*Oval.weight m g (Rigidity.pull m g (coeff u v) Q) Q=shift2 m g a u v := by
  obtain ⟨i,j,k⟩ := p
  unfold Rigidity.square at i j k
  constructor
  · rw [Oval.weight,i,j,k,mul_one];rfl
  rw [Rigidity.pairing,i,j,k,mul_one]
  rfl

lemma rows {u v : E} (p : Model Q u v) (m : Data) (g : ℝ →+* E) (a : E) :
    Rigidity.square (projection m g Q (coeff u v) a) .x=left m g a u v ∧
    Rigidity.square (projection m g Q (coeff u v) a) .y=right m g a u v := by
  obtain ⟨i,j⟩ := sizes p m g a
  rw [projection,Torque.amended,i,j]
  let x := Ruler.x Q
  let y := Ruler.y Q
  let c := coeff u v
  let h := size2 m g u v
  let k := shift2 m g a u v
  have b : B .x (h • Rigidity.pull m g c Q+k • Q)=(h*aa m g c+k) • x+(h*ab m g c) • y := by
    change h • (aa m g c • x+ab m g c • y)+k • x=_
    rw [smul_add,smul_smul,smul_smul,add_smul]
    abel
  have e : B .y (h • Rigidity.pull m g c Q+k • Q)=(h*ba m g c) • x+(h*bb m g c+k) • y := by
    change h • (ba m g c • x+bb m g c • y)+k • y=_
    rw [smul_add,smul_smul,smul_smul,add_smul]
    abel
  rw [Rigidity.square,Rigidity.square,b,e]
  exact ⟨expand p _ _,expand p _ _⟩

end
end Three.Aspect
