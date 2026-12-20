import UmbilicOrder

/-! Differential identities for size, side lengths and potential. -/
namespace Three.Umbilic
noncomputable section

variable {E : Type} [Field E] {c : ℝ →+* E} {D : E → E}
  {m : Model E} {x : V E} {u : I → E}

lemma two (d : Law D) (b : E) : D (b^2)=2*b*D b := by
  rw [pow_two,prodD d];ring

lemma three (d : Law D) (b : E) : D (b^3)=3*b^2*D b := by
  rw [pow_succ,prodD d,two d];ring

lemma total_zero (d : Law D) (h : ∀ i, D (u i)=0) : D (total u)=0 := by
  rw [total,d.add,d.add,h,h,h,zero_add,zero_add]

namespace Model.Geometry
variable (g : m.Geometry c)
include g

lemma radius [CharZero E] (d : Law D) : m.x ⋆₃ (D ∘ m.x)=m.ρ*D m.ρ := by
  have e := congrArg D g.size
  rw [dif_sq d,two d,mul_assoc] at e
  exact mul_left_cancel₀ two_ne_zero e

lemma rate (d : Delta c D) (i) :
    2*m.r i*D (m.r i)=m.L i*(D m.ρ-m.p i ⋆₃ (D ∘ m.x)) := by
  have e := congrArg D (g.length i)
  rw [two d.law,prodD d.law,g.ll _ _ d,zero_mul,zero_add,d.law.sub,
    dif_dot d.law,g.lp _ _ d,zero_dot,zero_add] at e
  exact e

lemma changeK (d : Delta c D) : D m.K=2*D m.U := by
  rw [g.mass,prodD d.law,dif_two d.law,d.law.add,g.hh _ d,zero_add,zero_mul,zero_add]

variable [LinearOrder E] [IsStrictOrderedRing E] (p : m.Positive)
include p

lemma fixed_rho (d : Law D) (h : D ∘ m.x=0) : D m.ρ=0 := by
  have e := g.radius d
  rw [h,dot_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_left p.rho.ne'

lemma fixed_length (d : Delta c D) (h : D ∘ m.x=0) (i) : D (m.r i)=0 := by
  have e := g.rate d i
  rw [g.fixed_rho p d.law h,h,dot_zero,sub_zero,mul_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero two_ne_zero (p.length i).ne')

lemma fixed_U (d : Delta c D) (h : D ∘ m.x=0) : D m.U=0 :=
  total_zero d.law (fun i => killDiv d.law (g.lk i _ d) (g.fixed_length p d h i))

lemma fixed_f (d : Delta c D) (h : D ∘ m.x=0) (i) : D (m.f i)=0 := by
  apply killDiv d.law
  · rw [prodD d.law,g.ll i _ d,g.lk i _ d,zero_mul,mul_zero,zero_add]
  rw [three d.law,g.fixed_length p d h,mul_zero]

lemma fixed_v (d : Delta c D) (h : D ∘ m.x=0) : m.v ⋆₃ (D ∘ m.v)=0 := by
  have e := congrArg D g.kinetic
  have f : D 4=0 := by rw [show (4:E)=2+2 by norm_num,d.law.add,dif_two d.law,zero_add]
  rw [dif_sq d.law,prodD d.law,prodD d.law,g.fixed_rho p d.law h,
    g.changeK d,g.fixed_U p d h,f,zero_mul,mul_zero,zero_add,zero_mul,mul_zero,mul_zero,zero_add] at e
  exact (mul_eq_zero.mp e).resolve_left two_ne_zero

end Model.Geometry
end
end Three.Umbilic
