import DilationFinal

/-! Two vertical changes span the horizontal tangent space, even when the radial direction is absent. -/
namespace Three.Circle
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation
variable {E : Type} [Field E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H : Idx → E}


def allowed (m : Data) (g : ℝ →+* E) (Q X : Idx → E) :=
  Moves g Q X ∧ Sphere.spin m g Q X=0

lemma allowed.scale (x : allowed m g Q X) (a : E) : allowed m g Q (a • X) :=
  ⟨x.1.scale _,by rw [spinScale,x.2,smul_zero]⟩

lemma allowed.sub (x : allowed m g Q X) (y : allowed m g Q Y) : allowed m g Q (X-Y) :=
  ⟨x.1.sub y.1,by rw [spinSub,x.2,y.2,sub_zero]⟩

lemma allowed.add (x : allowed m g Q X) (y : allowed m g Q Y) : allowed m g Q (X+Y) :=
  ⟨x.1.add y.1,by rw [spinSum,x.2,y.2,add_zero]⟩

lemma allowed.vertical (x : allowed m g Q X) (z : Delta g Z) (f : Z ∘ Q=0) :
    allowed m g Q (Z ∘ X) :=
  ⟨holds z f x.1,spin_next z x.2 (by rw [f,zero_left])⟩

lemma allowed.zero (m : Data) (g : ℝ →+* E) (Q : Idx → E) : allowed m g Q 0 := by
  refine ⟨?_,zeroSpin _ _ _⟩
  exact ⟨fun _ => 0,⟨⟨fun _ _ => (zero_add _).symm,fun _ _ => by
    simp only [zero_mul,mul_zero,add_zero]⟩,fun _ => rfl⟩,rfl⟩

lemma subV (d : Law D) (X Y : Idx → E) :
    D ∘ (X-Y)=D ∘ X-D ∘ Y := funext fun _ => d.sub _ _

lemma minus (m : Data) (g : ℝ →+* E) (X Y W : Idx → E) :
    Oval.weight m g (X-Y) W=Oval.weight m g X W-Oval.weight m g Y W := by
  rw [sub_eq_add_neg,←neg_one_smul E Y,Oval.lin,Oval.coeff,neg_one_mul,sub_eq_add_neg]

end
end Three.Circle
