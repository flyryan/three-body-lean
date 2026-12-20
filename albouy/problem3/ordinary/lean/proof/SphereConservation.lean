import SphereMass

/-! The relative mass forms agree identically with the conserved kinetic energy and angular momentum. -/
namespace Three.Sphere
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {E L : Type} [Field E] [Field L] {g : ℝ →+* E} {f : ℝ →+* L}
  {Q U V₁ W A : Idx → E} {q u v w : Idx → L} {a b : E} {m : Data}


lemma massK (m : Data) :
    sc (2*m.mass)*m.T=weight m sc velocity velocity := by
  have e : sc (2*m.mass)*sc ((2:ℝ)⁻¹)=sc m.mass := by
    rw [←map_mul,show 2*m.mass*(2:ℝ)⁻¹=m.mass by ring]
  change sc (2*m.mass)*(sc ((2:ℝ)⁻¹)*(_+_))=_
  rw [←mul_assoc,e,mul_add,←dot_mul,←dot_mul,first,second]
  change _=sc (m.m₁*m.m₂)*(edgeV .x ⋆₃ edgeV .x)+sc (m.m₂*m.m₃)*(edgeV .y ⋆₃ edgeV .y)+
    sc (m.m₁*m.m₃)*((edgeV .x+edgeV .y) ⋆₃ edgeV .z)
  rw [dot_add,dot_add,dot_mul,dot_mul,dot_mul,dot_mul,add_dot]
  ring

lemma massL (m : Data) : sc m.mass • m.L=Ruler.moment m := by
  rw [Data.L,smul_add,←cross_scaled,←cross_scaled,first,second]
  change _=sc (m.m₁*m.m₂) • (edgeP .x ×₃ edgeV .x)+sc (m.m₂*m.m₃) • (edgeP .y ×₃ edgeV .y)+
    sc (m.m₁*m.m₃) • ((edgeP .x+edgeP .y) ×₃ edgeV .z)
  rw [cross_sum,cross_sum,cross_scaled,cross_scaled,cross_scaled,cross_scaled,sum_cross,smul_add]
  exact add_add_add_comm _ _ _ _

def spin {A : Type} [CommRing A] (m : Data) (c : ℝ →+* A) :=
  Ruler.rot (c (m.m₁*m.m₂)) (c (m.m₂*m.m₃)) (c (m.m₁*m.m₃))

lemma spinMap {A B : Type} [CommRing A] [CommRing B] (m : Data)
    (c : ℝ →+* A) (f : A →+* B) (q u : Idx → A) :
    f ∘ spin m c q u=spin m (f.comp c) (f ∘ q) (f ∘ u) :=
  Ruler.map_rot f _ _ _ _ _

end
end Three.Sphere
