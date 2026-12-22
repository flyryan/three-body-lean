import RoundPrincipal

/-! The bracket of two principal displacements differs from the expected derivative only in their own span and the normal. -/
namespace Three.Round
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle
variable {E : Type} [Field E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H B C P N : Idx → E}
  {o : V E} {L I : E → E} {k : E}


lemma correction (d : Delta g D) (j : Delta g J)
    (p : D ∘ N=k • (D ∘ Q)+a • N) (q : J ∘ N=k • (J ∘ Q)+b • N) :
    bracket D J ∘ N-k • (bracket D J ∘ Q)=
      ((D k-a*k) • (J ∘ Q)-(J k-b*k) • (D ∘ Q))+(D b-J a) • N := by
  rw [vec,vec,q,p,addV d.law,addV j.law,coeffV d.law,coeffV d.law,coeffV j.law,coeffV j.law,
    p,q]
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma exchanged (n : RadialNormal m g Q N o)
    (d : Delta g D) (p : principal m g Q N k D) (j : Delta g J) :
    Oval.weight m g (J ∘ N-k • (J ∘ Q)) (D ∘ Q)=0 := by
  rw [minus,Oval.coeff,exchange n j d,p _ ⟨_,j,rfl⟩,Oval.sym m g (D ∘ Q),sub_self]

lemma separate (n : RadialNormal m g Q N o)
    (x : Moves g Q X) (y : Moves g Q Y)
    (p : Oval.weight m g R X=0) (q : Oval.weight m g R Y=0)
    (e : R=(a • X-b • Y)+t • N) [LinearOrder E] [IsStrictOrderedRing E] :
    a • X=b • Y := by
  have l := x.scale a |>.sub (y.scale b)
  have z : Oval.weight m g R (a • X-b • Y)=0 := by
    rw [right_sub,right_coeff,right_coeff,p,q,mul_zero,mul_zero,sub_zero]
  rw [e,Oval.lin,Oval.coeff,n.orthogonal _ l,mul_zero,add_zero] at z
  exact sub_eq_zero.mp (Classical.byContradiction (fun i => (Oval.positive m g i).ne' z))

end
end Three.Round
