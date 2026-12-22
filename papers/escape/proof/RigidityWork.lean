import RigidityCoordinates

/-! Virtual work along any displacement recovers the three fractional distance rates. -/
namespace Three.Rigidity
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {E : Type} [Field E] {m : Data} {g : ℝ →+* E} {D : E → E}
  {a b c d u v s t : E} {Q A U W : Idx → E} {f r j : Edge → E}
open Axial Ruler Sphere


lemma pairing (m : Data) (g : ℝ →+* E) (f : Edge → E) (Q W : Idx → E) :
    Oval.weight m g (pull m g f Q) W = -(g m.mass) *
      (g (m.m₁*m.m₂)*f .x*(B .x Q ⋆₃ B .x W)+g (m.m₂*m.m₃)*f .y*(B .y Q ⋆₃ B .y W)+
       g (m.m₁*m.m₃)*f .z*(B .z Q ⋆₃ B .z W)) := by
  change g _ *((aa m g f • Ruler.x Q+ab m g f • Ruler.y Q) ⋆₃ Ruler.x W)+
    g _ *((ba m g f • Ruler.x Q+bb m g f • Ruler.y Q) ⋆₃ Ruler.y W)+
    g _ *(((aa m g f • Ruler.x Q+ab m g f • Ruler.y Q)+
       (ba m g f • Ruler.x Q+bb m g f • Ruler.y Q)) ⋆₃ (Ruler.x W+Ruler.y W)) =
    -(g m.mass) * (g _*f .x*(Ruler.x Q ⋆₃ Ruler.x W)+g _*f .y*(Ruler.y Q ⋆₃ Ruler.y W)+
      g _*f .z*((Ruler.x Q+Ruler.y Q) ⋆₃ (Ruler.x W+Ruler.y W)))
  simp only [add_dot,dot_add,mul_dot,aa,ab,ba,bb,Data.mass,map_add,map_mul]
  ring

lemma stationary [LinearOrder E] [IsStrictOrderedRing E] (n : Ruler.x Q ×₃ Ruler.y Q≠0)
    (h : Sphere.spin m g Q W=0) (e : ∀ t, B t Q ⋆₃ B t W=0) : W=0 := by
  obtain ⟨f,l⟩ := represent n h
  by_contra k
  have u := (Oval.positive m g k).ne'
  apply u
  calc
    _ = Oval.weight m g (pull m g f Q) W := by rw [←l]
    _ = 0 := by rw [pairing,e,e,e];ring

lemma homothety [LinearOrder E] [IsStrictOrderedRing E] (n : Ruler.x Q ×₃ Ruler.y Q≠0)
    (h : Sphere.spin m g Q W=0) (e : ∀ i, B i Q ⋆₃ B i W=a*(B i Q ⋆₃ B i Q)) :
    W=a • Q := by
  apply sub_eq_zero.mp
  apply stationary (m:=m) (g:=g) n
  · rw [spinSub,spinScale,h,Sphere.spin,Ruler.rot,cross_self,cross_self,cross_self,
      smul_zero,smul_zero,smul_zero,add_zero,add_zero,smul_zero,sub_zero]
  intro i
  rw [show B i (W-a • Q)=B i W-B i (a • Q) from Axial.sub i false W _,
    show B i (a • Q)=a • B i Q from Axial.scale a i false Q,dot_sub,dot_mul,e,sub_self]

end
end Three.Rigidity
