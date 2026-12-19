import UmbilicDirections

/-! The three length rates cannot have a common nonzero logarithmic
derivative at fixed size. Equal normalized shapes in two directions
give equality of the two respective logarithmic derivatives. -/
namespace Three.Umbilic
noncomputable section
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {c : ℝ →+* E} {m : Model E} {i j k : I} {D : E → E} {b : E}

namespace Model.Geometry
variable (g : m.Geometry c) (p : m.Positive) (d : Delta c D)
include g p d

lemma read (s : D m.ρ=0) (h : D (m.r i)=b*m.r i) :
    m.p i ⋆₃ (D ∘ m.x-(2*b) • m.x)= -(2*b*m.ρ) := by
  have z := g.rate d i
  rw [s,h] at z
  rw [dot_sub,dot_mul]
  apply mul_left_cancel₀ (p.coeff i).ne'
  linear_combination z - 2*b*g.length i

lemma same (h : D (m.r i)=b*m.r i)
    (t : m.p i ⋆₃ m.x=m.p j ⋆₃ m.x) : D (m.r j)=b*m.r j := by
  have k := congrArg D t
  rw [dif_dot d.law,dif_dot d.law,g.lp i _ d,g.lp j _ d,zero_dot,zero_add,zero_add] at k
  have a := g.rate d i
  rw [h,k] at a
  have l := g.length i
  rw [t] at l
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero (p.coeff i).ne') (p.length j).ne')
  linear_combination m.L i*g.rate d j - m.L j*a + 2*b*m.L j*l - 2*b*m.L i*g.length j

lemma no_scale (s : D m.ρ=0) (h : ∀ i, D (m.r i)=b*m.r i) : b=0 := by
  have y := not_line (g.flat 0) (g.flat 1) (g.flat 2) (g.split 0 1 (by decide))
    (g.split 0 2 (by decide)) (g.split 1 2 (by decide)) (g.unit 0) (g.unit 1) (g.unit 2)
    (g.read p d s (h 0)) (g.read p d s (h 1)) (g.read p d s (h 2))
  have e := (mul_eq_zero.mp (neg_eq_zero.mp y)).resolve_right p.rho.ne'
  exact (mul_eq_zero.mp e).resolve_left two_ne_zero

lemma rate_f (i) : D (m.r i)=b*m.r i ↔ D (m.f i)= -(3*b)*m.f i := by
  have y := g.df p d i
  constructor
  · intro u
    apply mul_right_cancel₀ (p.length i).ne'
    rw [u] at y
    linear_combination y
  intro w
  have q : 0<m.f i := div_pos (mul_pos (p.coeff _) (p.coupling _)) (pow_pos (p.length _) _)
  rw [w] at y
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (3:E)≠0) q.ne')
  linear_combination y

end Model.Geometry
end
end Three.Umbilic
