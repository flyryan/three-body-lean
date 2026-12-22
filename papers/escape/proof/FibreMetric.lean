import FibreMass

namespace Three.RealPhase.Fibre.Mix
noncomputable section
variable {E : Type} [Field E] {g : Mix E} {m : Data} {ι : ℝ →+* E} {Z : E → E}

structure Fixed (g : Mix E) (Z : E → E) : Prop where
  a : Z g.a=0
  b : Z g.b=0
  c : Z g.c=0

namespace Fits
variable (k : g.Fits m ι)
include k
lemma constant (s : ∀ r, Z (ι r)=0) : g.Fixed Z := by
  have t : ∀ r∈ι.range, Z r=0 := by rintro _ ⟨v,rfl⟩;exact s v
  exact ⟨t _ k.ra,t _ k.rb,t _ k.rc⟩

lemma column₁ (i) : ι (m.cl (edge i))=g.a*g.dir i := by
  fin_cases i
  · exact k.aa.symm
  · exact (map_neg ι _).trans k.ac.symm
  · change ι m.m₁⁻¹=g.a*(g.a+g.c)
    rw [mul_add,k.aa,k.ac,map_add];ring

lemma column₂ (i) : ι (m.cr (edge i))=g.c*g.dir i+g.b*g.alt i := by
  fin_cases i
  · change ι (-m.m₂⁻¹)=g.c*g.a+g.b*0
    rw [map_neg,←k.ac,mul_zero,add_zero,mul_comm]
  · exact k.cc.symm
  · change ι m.m₃⁻¹=g.c*(g.a+g.c)+g.b*g.b
    rw [mul_add,add_assoc,k.cc,mul_comm g.c g.a,k.ac,map_add];ring

lemma dot (i j) : g.dir i*g.dir j+g.alt i*g.alt j≠0 := by
  have a := (inv_pos.mpr m.h₁).ne'
  have b := (inv_pos.mpr m.h₂).ne'
  have c := (inv_pos.mpr m.h₃).ne'
  have ab := (add_pos (inv_pos.mpr m.h₁) (inv_pos.mpr m.h₂)).ne'
  have bc := (add_pos (inv_pos.mpr m.h₂) (inv_pos.mpr m.h₃)).ne'
  have ac := (add_pos (inv_pos.mpr m.h₁) (inv_pos.mpr m.h₃)).ne'
  have x : m.cl (edge j)≠0 := by
    fin_cases j
    · exact ab
    · exact neg_ne_zero.mpr b
    · exact a
  have y : m.cr (edge j)≠0 := by
    fin_cases j
    · exact neg_ne_zero.mpr b
    · exact bc
    · exact c
  have z : m.cl (edge j)+m.cr (edge j)≠0 := by
    fin_cases j
    · change m.m₁⁻¹+m.m₂⁻¹+ -m.m₂⁻¹≠0
      rwa [add_neg_cancel_right]
    · change -m.m₂⁻¹+(m.m₂⁻¹+m.m₃⁻¹)≠0
      rwa [neg_add_cancel_left]
    · exact ac
  fin_cases i
  · change g.a*g.dir j+0*g.alt j≠0
    rw [zero_mul,add_zero,←k.column₁];exact (map_ne_zero_iff _ ι.injective).mpr x
  · change g.c*g.dir j+g.b*g.alt j≠0
    rw [←k.column₂];exact (map_ne_zero_iff _ ι.injective).mpr y
  · change (g.a+g.c)*g.dir j+g.b*g.alt j≠0
    rw [add_mul,add_assoc,←k.column₁,←k.column₂,←map_add]
    exact (map_ne_zero_iff _ ι.injective).mpr z
end Fits

end
end Three.RealPhase.Fibre.Mix
