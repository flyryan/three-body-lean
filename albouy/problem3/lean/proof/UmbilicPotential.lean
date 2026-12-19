import UmbilicFrame

/-! Along a constant-size variation the force derivative has a
positive quadratic form on horizontal directions. -/
namespace Three.Umbilic
noncomputable section

variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {c : ℝ →+* E} {D : E → E} {m : Model E}

namespace Model.Geometry
variable (s : m.Geometry c) (p : m.Positive) (d : Delta c D)
include s p d

lemma dU_term (i : I) :
    2*D (m.k i/m.r i)=m.f i*(m.p i ⋆₃ (D ∘ m.x)-D m.ρ) := by
  apply mul_right_cancel₀ (pow_ne_zero 3 (p.length i).ne')
  have b := ZPlane.inverse_square_rate d.law (p.length i).ne' (s.lk i _ d)
  rw [←pow_two,two d.law,s.rate d] at b
  rw [b,Model.f,mul_right_comm _ _ (m.r i ^ 3),div_mul_cancel₀ _ (pow_ne_zero 3 (p.length i).ne')]
  ring

lemma dU (z : D m.ρ=0) : 2*D m.U=m.g ⋆₃ (D ∘ m.x) := by
  rw [Model.U,total,d.law.add,d.law.add,mul_add,mul_add,
    s.dU_term p d,s.dU_term p d,s.dU_term p d,z]
  simp only [Model.g,total,add_dot,mul_dot,sub_zero]

lemma df (i) : D (m.f i)*m.r i= -(3*m.f i*D (m.r i)) := by
  have t : m.f i*m.r i^3=m.L i*m.k i := div_mul_cancel₀ _ (pow_ne_zero 3 (p.length i).ne')
  have k := congrArg D t
  rw [prodD d.law,three d.law,prodD d.law,s.ll _ _ d,s.lk _ _ d,
    zero_mul,mul_zero,zero_add] at k
  apply mul_right_cancel₀ (pow_ne_zero 2 (p.length i).ne')
  linear_combination k

lemma term_scale (z : D m.ρ=0) (i) :
    (2*m.r i^2) * (D (m.f i)*(m.p i ⋆₃ (D ∘ m.x))) =
      (3*m.f i*m.L i) * (m.p i ⋆₃ (D ∘ m.x))^2 := by
  have a := s.rate d i
  rw [z,zero_sub] at a
  linear_combination
    (2*m.r i*(m.p i ⋆₃ (D ∘ m.x)))*s.df p d i -
    (3*m.f i*(m.p i ⋆₃ (D ∘ m.x)))*a

lemma signs (z : D m.ρ=0) (i) :
    0≤D (m.f i)*(m.p i ⋆₃ (D ∘ m.x)) ∧
    (D (m.f i)*(m.p i ⋆₃ (D ∘ m.x))=0 → m.p i ⋆₃ (D ∘ m.x)=0) := by
  have a : 0 < 2*m.r i^2 := mul_pos zero_lt_two (pow_pos (p.length i) _)
  have b : 0<m.f i := div_pos (mul_pos (p.coeff _) (p.coupling _)) (pow_pos (p.length _) _)
  have r : 0<3*m.f i*m.L i := mul_pos (mul_pos (by norm_num) b) (p.coeff _)
  have e := s.term_scale p d z i
  constructor
  · apply nonneg_of_mul_nonneg_right _ a
    rw [e]
    exact mul_nonneg r.le (sq_nonneg _)
  intro w
  rw [w,mul_zero] at e
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp e.symm).resolve_left r.ne')

end Model.Geometry
end
end Three.Umbilic
