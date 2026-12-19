import UmbilicPlace

/-! Contract the equation of motion with the affine normal. Clear the
speed using fixed energy. A cubic pole is left at a binary shape. -/
namespace Three.Umbilic
noncomputable section
variable {E : Type} [Field E] {c : ℝ →+* E} {F Z D : E → E}
  {m : Model E} {a w n : V E} {b : E}

lemma permute (v : I → E) {i j k : I} (x : j≠i) (y : k≠i) (z : k≠j) :
    total v=v i+v j+v k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | exact (x rfl).elim | exact (y rfl).elim | exact (z rfl).elim | unfold total;ring!

namespace Model
variable (m : Model E)
def gap (a : V E) (i : I) := a ⋆₃ m.x-m.ρ*(a ⋆₃ m.p i)
def term (a : V E) (B : E) (i : I) :=
  m.L i*m.k i*m.gap a i+B*(m.k i*(m.r i)^2)
def Balance (a : V E) (A B : E) := total (fun i => m.term a B i/(m.r i)^3)=A
end Model

namespace Model.Geometry
variable (g : m.Geometry c) [CharZero E]
include g

lemma contract (t : m.Motion c F) (s : Sheet c F Z m.x m.v w n)
    (u : Affine c m.x n a b) :
    m.N n=m.K*(2*b*m.ρ-n ⋆₃ m.x/m.ρ) := by
  have j := s.curvature
  rw [u.parallel t.time,t.speed,mul_dot,g.kinetic,t.acceleration,dot_sub,dot_sub,dot_mul,
    dot_mul,dot_mul,s.normal,mul_zero,Model.normal] at j
  simp only [div_eq_mul_inv] at j ⊢
  apply mul_left_cancel₀ (show (2:E)≠0 by exact two_ne_zero)
  linear_combination -j

omit [CharZero E] in
lemma split_normal (u : Affine c m.x n a b) (i) :
    m.L i*(n ⋆₃ m.x-m.ρ*(n ⋆₃ m.p i)) =
    m.L i*m.gap a i+b*m.ρ*(m.r i)^2 := by
  rw [Model.gap,u.normal,add_dot,add_dot,mul_dot,mul_dot,g.size,g.length,dot_comm (m.p i)]
  ring

end Model.Geometry
end
end Three.Umbilic
