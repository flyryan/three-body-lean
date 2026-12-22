import DilationRank

/-! Changes of kinetic pairing and angular momentum in any real derivation. -/
namespace Three.Dilation
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere
variable {E : Type} [Field E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A W X Y V₁ : Idx → E} {r f : Edge → E}


lemma spin_flip (m : Data) (g : ℝ →+* E) (Q U : Idx → E) :
    Sphere.spin m g Q U= -Sphere.spin m g U Q := by
  simp only [Sphere.spin,Ruler.rot]
  rw [cross_flip (Ruler.x Q),cross_flip (Ruler.y Q),
    cross_flip (Ruler.x Q+Ruler.y Q),smul_neg,smul_neg,smul_neg]
  abel

lemma spin_rate (m : Data) (d : Delta g D) (Q U : Idx → E) :
    D ∘ Sphere.spin m g Q U=
      Sphere.spin m g (D ∘ Q) U+Sphere.spin m g Q (D ∘ U) := by
  have x (T : Idx → E) : D ∘ Ruler.x T=Ruler.x (D ∘ T) := rfl
  have y (T : Idx → E) : D ∘ Ruler.y T=Ruler.y (D ∘ T) := rfl
  simp only [Sphere.spin,Ruler.rot,dif_add d.law,dif_const_smul d.law (d.fixed _),
    dif_cross d.law,x,y,smul_add]
  abel

lemma metric_rate (m : Data) (d : Delta g D) (Q U : Idx → E) :
    D (Oval.weight m g Q U)=
      Oval.weight m g (D ∘ Q) U+Oval.weight m g Q (D ∘ U) := by
  simp only [Oval.weight,d.law.add,prodD d.law,d.fixed,dif_dot d.law,Stretch.diffB d.law]
  ring

lemma spin_next (d : Delta g D) (z : Sphere.spin m g Q W=0)
    (l : Sphere.spin m g (D ∘ Q) W=0) : Sphere.spin m g Q (D ∘ W)=0 := by
  have i := spin_rate m d Q W
  rw [z,dif_zero d.law,l,zero_add] at i
  exact i.symm

lemma zero_left (m : Data) (g : ℝ →+* E) (U : Idx → E) :
    Sphere.spin m g 0 U=0 := by rw [spin_flip,zeroSpin,neg_zero]

lemma left_scale (m : Data) (g : ℝ →+* E) (X W : Idx → E) (a : E) :
    Sphere.spin m g (a • X) W=a • Sphere.spin m g X W := by
  rw [spin_flip,spinScale,spin_flip m g X W,smul_neg]

end
end Three.Dilation
