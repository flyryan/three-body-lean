import LineJointFinal

/-! Read the three inverse-mass lengths in terms of the three pair couplings. -/
namespace Three.LineOrdered
noncomputable section
open RealPhase RealPhase.Fibre Umbilic Collinear LineReal LineFlex LineOrder ComplexConjugate
variable {E : Type} [Field E] {ι : ℝ →+* E} {g : Mix E} {f : Mix ℝ} {σ : Edge → ℝ}
  {i j k : I} {m : Data} {a w : ℂ} {p q r : ℝ}


def product (m : Data) := m.G*m.m₁*m.m₂*m.m₃

theorem pos (m : Data) : 0<product m :=
  mul_pos (mul_pos (mul_pos m.hG m.h₁) m.h₂) m.h₃

def dot (a w : ℂ) := a.re*w.re+a.im*w.im

structure Scaled (f : Mix ℝ) (m : Data) : Prop where
  aa : f.a*f.a=m.m₁⁻¹+m.m₂⁻¹
  ac : f.a*f.c= -m.m₂⁻¹
  cc : f.c*f.c+f.b*f.b=m.m₂⁻¹+m.m₃⁻¹

theorem scaled (l : g.Fits m ι) (h : Matched ι g f) : Scaled f m := by
  constructor <;> apply ι.injective
  · rw [map_mul,h.left,l.aa]
  · rw [map_mul,h.left,h.off,l.ac,map_neg]
  rw [map_add,map_mul,map_mul,h.right,h.off,l.cc]

theorem lengths (t : Scaled f m) (i : I) :
    product m * (f.dir i*f.dir i + f.alt i*f.alt i) =
      Umbilic.total (charge m) - charge m i := by
  have h1 := m.h₁.ne'
  have h2 := m.h₂.ne'
  have h3 := m.h₃.ne'
  fin_cases i
  · change product m*(f.a*f.a + 0*0)=_
    rw [t.aa]
    change _=m.G*m.m₁*m.m₂+m.G*m.m₂*m.m₃+m.G*m.m₁*m.m₃-m.G*m.m₁*m.m₂
    unfold product
    field_simp
    ring
  · change product m*(f.c*f.c+f.b*f.b)=_
    rw [t.cc]
    change _=m.G*m.m₁*m.m₂+m.G*m.m₂*m.m₃+m.G*m.m₁*m.m₃-m.G*m.m₂*m.m₃
    unfold product
    field_simp
    ring
  change product m*((f.a+f.c)*(f.a+f.c)+f.b*f.b)=_
  rw [show (f.a+f.c)*(f.a+f.c)+f.b*f.b=
    f.a*f.a+2*(f.a*f.c)+(f.c*f.c+f.b*f.b) by ring,t.aa,t.ac,t.cc]
  change _=m.G*m.m₁*m.m₂+m.G*m.m₂*m.m₃+m.G*m.m₁*m.m₃-m.G*m.m₁*m.m₃
  unfold product
  field_simp
  ring

end
end Three.LineOrdered
