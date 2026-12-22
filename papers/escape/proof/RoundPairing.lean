import RoundSymmetry

/-! A twice differentiated orthogonality relation determines a mixed curvature coefficient. -/
namespace Three.Round
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle
variable {E : Type} [Field E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H B C P N : Idx → E}
  {o : V E} {L I : E → E} {k : E}


lemma twice_zero (d : Delta g Z) (t : Oval.weight m g X Y=0) :
    Oval.weight m g (Z ∘ X) Y+Oval.weight m g X (Z ∘ Y)=0 := by
  have h := congrArg Z t
  rwa [metric_rate m d,d.law.zero] at h

lemma three (d : Delta g Z) (t : Oval.weight m g X Y=0)
    (a : Oval.weight m g (Z ∘ (Z ∘ X)) Y=Oval.weight m g (Z ∘ X) (Z ∘ Y)) :
    3*Oval.weight m g (Z ∘ X) (Z ∘ Y)+Oval.weight m g X (Z ∘ (Z ∘ Y))=0 := by
  have h := congrArg Z (twice_zero d t)
  rw [d.law.add,metric_rate m d,metric_rate m d,d.law.zero,a] at h
  linear_combination h

lemma match_pair (d : Delta g Z) (t : Oval.weight m g X W=0)
    (a : Oval.weight m g (Z ∘ (Z ∘ X)) W=Oval.weight m g (Z ∘ X) (Z ∘ W))
    (e : Oval.weight m g U W=0) (i : Z ∘ U=W)
    (x : Oval.weight m g X (Z ∘ W)=k*Oval.weight m g U (Z ∘ W))
    (j : ∃ a b : E, Z ∘ (Z ∘ W)=a • W+b • (Z ∘ W))
    [CharZero E] :
    Oval.weight m g (Z ∘ X) W=k*Oval.weight m g W W ∧
    Oval.weight m g (Z ∘ X) (Z ∘ W)=k*Oval.weight m g W (Z ∘ W) := by
  have l := twice_zero d t
  have r := twice_zero d e
  rw [i] at r
  refine ⟨by linear_combination l-x-k*r,?_⟩
  have b := three d t a
  have c := three d e (by rw [i,Oval.sym])
  obtain ⟨p,q,z⟩ := j
  have y : Oval.weight m g X (Z ∘ (Z ∘ W))=k*Oval.weight m g U (Z ∘ (Z ∘ W)) := by
    rw [z,Oval.sym,Oval.lin,Oval.coeff,Oval.coeff,Oval.sym m g W X,t,Oval.sym m g (Z ∘ W) X,x,
      Oval.sym m g U (p • W + q • (Z ∘ W)),Oval.lin,Oval.coeff,Oval.coeff,Oval.sym m g W U,e,Oval.sym m g (Z ∘ W) U]
    ring
  rw [i] at c
  apply mul_left_cancel₀ (by norm_num : (3:E)≠0)
  linear_combination b-y-k*c

end
end Three.Round
