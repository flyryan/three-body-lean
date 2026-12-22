import UmbilicBalance

/-! The only terms remaining after multiplication by a vanishing
distance cubed are proportional to the gap in the corresponding
binary direction. -/
namespace Three.Umbilic
noncomputable section
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {c : ℝ →+* E} {F Z D : E → E} {m : Model E} {a w n : V E} {b : E}

namespace Model.Geometry
variable (g : m.Geometry c) (p : m.Positive)
include g p

lemma term_id (u : Affine c m.x n a b) (i) (C) :
    m.term a (b*m.ρ-2*C) i/(m.r i)^3=
    m.f i*(n ⋆₃ m.x-m.ρ*(n ⋆₃ m.p i))-2*C*(m.k i/m.r i) := by
  have j := (p.length i).ne'
  rw [Model.term,Model.f]
  field_simp
  linear_combination -(m.k i)*g.split_normal u i

lemma balance (t : m.Motion c F) (s : Sheet c F Z m.x m.v w n)
    (u : Affine c m.x n a b) (v : Slice c m D a) :
    ∃ A B, D A=0 ∧ D B=0 ∧ m.Balance a A B := by
  let C := 2*b*m.ρ-n ⋆₃ m.x/m.ρ
  have j : D C=0 := by
    have l : D (n ⋆₃ m.x)=0 := by
      rw [dif_dot v.dir.law,u.parallel v.dir,mul_dot,u.tangent _ v.dir,dot_comm,
        g.radius v.dir.law,v.size,mul_zero,mul_zero,zero_add]
    unfold C
    rw [v.dir.law.sub,prodD v.dir.law,prodD v.dir.law,dif_two v.dir.law,u.factor _ v.dir,
      v.size,killDiv v.dir.law l v.size]
    ring
  refine ⟨2*m.h*C,b*m.ρ-2*C,?_,?_,?_⟩
  · rw [prodD v.dir.law,prodD v.dir.law,dif_two v.dir.law,g.hh _ v.dir,j,
      zero_mul,mul_zero,zero_add,zero_mul,mul_zero,zero_add]
  · rw [v.dir.law.sub,prodD v.dir.law,prodD v.dir.law,dif_two v.dir.law,u.factor _ v.dir,
      v.size,j,zero_mul,mul_zero,zero_add,zero_mul,mul_zero,zero_add,sub_zero]
  have r : m.N n=m.K*C := g.contract t s u
  rw [g.mass,Model.N,Model.U,total,total] at r
  rw [Model.Balance,total,g.term_id p u,g.term_id p u,g.term_id p u]
  linear_combination r

end Model.Geometry
end
end Three.Umbilic
