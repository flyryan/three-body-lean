import DilationBilinear

/-! The generic motion, a nonzero vertical variation, and the homogeneous force law. -/
namespace Three.Dilation
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A W X Y V₁ : Idx → E} {r f : Edge → E}


structure Motion (m : Data) (g : ℝ →+* E) (Q U A : Idx → E) (F Z : E → E) : Prop where
  force : ∃ r f, Rigidity.Newton m g Q r f ∧ A=Rigidity.pull m g f Q
  flow : Delta g F
  q : F ∘ Q=U
  u : F ∘ U=A
  angular : ∀ D, Delta g D → D ∘ Sphere.spin m g Q U=0
  vertical : Delta g Z
  fixed : Z ∘ Q=0
  active : Z ∘ U≠0
  energy : Oval.weight m g U (Z ∘ U)=0

lemma scale_force (w : Rigidity.Newton m g Q r f) (d : Delta g D)
    (e : D ∘ Q=t • Q) :
    D ∘ Rigidity.pull m g f Q=(-(2:E)*t) • Rigidity.pull m g f Q := by
  have l : D ∘ f=(-(3:E)*t) • f := by
    funext i
    change D (f i)=(-(3:E)*t)*f i
    have i' : B i (t • Q)=t • B i Q := Axial.scale t i false Q
    rw [w.rate d e i,i',Rigidity.radial,dot_mul,mul_div_cancel_right₀ _ (w.distinct i)]
    ring
  rw [change_pull m d,l,e]
  funext k
  rcases k with i|i <;>
    simp only [Rigidity.pull,mix,aa,ab,ba,bb,pack,Ruler.x,Ruler.y,Sum.elim_inl,Sum.elim_inr,
      Function.comp_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

end
end Three.Dilation
