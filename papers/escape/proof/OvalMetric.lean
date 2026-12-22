import OvalEval

/-! The positive quadratic form on the two relative velocities, normalized by twice the total mass. -/
namespace Three.Oval
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch
variable {A E : Type} [CommRing A] [CommRing E] {m : Data}
  {u v w : Idx → A}


def weight (m : Data) (g : ℝ →+* A) (u v : Idx → A) : A :=
  g (m.m₁*m.m₂)*(B .x u ⋆₃ B .x v)+g (m.m₂*m.m₃)*(B .y u ⋆₃ B .y v)+
    g (m.m₁*m.m₃)*(B .z u ⋆₃ B .z v)

variable (m : Data) (g : ℝ →+* A)

lemma mapWeight (f : A →+* E) (u v : Idx → A) :
    f (weight m g u v)=weight m (f.comp g) (f ∘ u) (f ∘ v) := by
  have k (t) (p : Idx → A) : f ∘ B t p=B t (f ∘ p) := hom f t false p
  simp only [weight,RingHom.comp_apply,map_add,map_mul,map_dot,k]

lemma sym (u v : Idx → A) : weight m g u v=weight m g v u := by
  rw [weight,weight,dot_comm (B .x u),dot_comm (B .y u),dot_comm (B .z u)]

lemma lin (u v w : Idx → A) : weight m g (u+v) w=weight m g u w+weight m g v w := by
  have k (t) : B t (u+v)=B t u+B t v := Axial.add t false u v
  simp only [weight,k,add_dot];ring

lemma coeff (c : A) (u v : Idx → A) : weight m g (c • u) v=c*weight m g u v := by
  have k (t) : B t (c • u)=c • B t u := Axial.scale c t false u
  simp only [weight,k,mul_dot];ring

lemma orthog (u v : Idx → A) (a b : A) (o : weight m g u v=0) :
    weight m g (a • u+b • v) (a • u+b • v)=
      weight m g u u*(a*a)+weight m g v v*(b*b) := by
  rw [lin,coeff,coeff,sym m g u (_+_),lin,coeff,coeff,sym m g v u,
    sym m g v (_+_),lin,coeff,coeff,o]
  ring

end
end Three.Oval
