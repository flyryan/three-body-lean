import CircleTwice

/-! The differentiated virial identity forces zero instantaneous power in a family with constant inertia. -/
namespace Three.Circle
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H : Idx → E}
variable {f r : Edge → E}


lemma edge_work (j : Rigidity.Newton m g Q r f) (d : Delta g F)
    (e : F ∘ Q=U) (k : ℝ) (i : Edge) :
    F (g k*f i*(B i Q ⋆₃ B i Q))= -(g k*f i*(B i Q ⋆₃ B i U)) := by
  rw [prodD d.law,prodD d.law,d.fixed,j.rate d e,dif_sq d.law,Stretch.diffB d.law,e]
  linear_combination -(3*g k*f i)*(radial_mul (j.distinct i) (B i U))

lemma virial (j : Rigidity.Newton m g Q r f) (d : Delta g F)
    (e : F ∘ Q=U) :
    F (Oval.weight m g (Rigidity.pull m g f Q) Q)=
      -Oval.weight m g (Rigidity.pull m g f Q) U := by
  rw [Rigidity.pairing,Rigidity.pairing,prodD d.law,d.law.neg,d.fixed,d.law.add,d.law.add,
    edge_work j d e,edge_work j d e,edge_work j d e]
  ring

lemma power (v : Motion m g Q U A F Z) (p : Oval.weight m g Q U=0) :
    Oval.weight m g A U=0 := by
  have z := congrArg F p
  rw [metric_rate m v.flow,v.q,v.u,Oval.sym m g Q,v.flow.law.zero] at z
  have t := congrArg F z
  have k : F (Oval.weight m g A Q)= -Oval.weight m g A U := by
    obtain ⟨r,f,j,i⟩ := v.force
    rw [i]
    exact virial j v.flow v.q
  rw [v.flow.law.add,metric_rate m v.flow,v.u,Oval.sym m g U,k,v.flow.law.zero] at t
  linear_combination t

end
end Three.Circle
