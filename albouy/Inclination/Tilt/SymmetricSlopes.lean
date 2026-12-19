module

public import Tilt.Weights

/-! A tie between normalized slopes identifies a pair of equal masses. -/
@[expose] public section
noncomputable section
namespace Tilt

variable {F : Type} [Field F] [Algebra ℝ F] [LinearOrder F] [IsStrictOrderedRing F]
  {D : Derivation ℤ F F} {R : F} {i j h : Edge F}

def intensity (R f : F) := f*(1-R*f)*(1+(1-R)*f)

theorem Side.intensity (s : Side D R 0 i) :
    i.c^2 * algebraMap ℝ F i.L = (algebraMap ℝ F i.μ)^2 * Tilt.intensity R i.fraction := by
  have := s.length
  rw [← s.norm,Edge.c,Edge.weight,Tilt.intensity,Edge.fraction]
  have z : 1-R*(i.A^2/i.d^2) = i.B^2/i.d^2 := by
    field_simp
    linear_combination s.sq
  have y : 1+(1-R)*(i.A^2/i.d^2) = (i.A^2+i.B^2)/i.d^2 := by
    field_simp
    linear_combination s.sq
  rw [z,y]
  field_simp

theorem Side.equal (s : Side D R 0 i) (t : Side D R 0 j) (p : Pair i j)
    (eq : i.fraction = j.fraction) (mix : i.c+j.c=0) (ni : i.c ≠ 0) : i.L = j.L := by
  have g := s.intensity
  have h := t.intensity
  rw [← eq,eq_neg_of_add_eq_zero_right mix,neg_sq] at h
  apply p.mono
  apply (algebraMap ℝ F).injective
  rw [map_mul,map_mul,map_pow,map_pow]
  apply mul_left_cancel₀ (pow_ne_zero 2 ni)
  linear_combination (algebraMap ℝ F i.μ)^2*h - (algebraMap ℝ F j.μ)^2*g

def Twins (i j : Edge F) : Prop := i.L = j.L ∧
  ((i.A=j.A ∧ i.B= -j.B) ∨ (i.A= -j.A ∧ i.B=j.B))

theorem Side.twins (s : Side D R 0 i) (t : Side D R 0 j) (p : Pair i j)
    (eq : i.fraction = j.fraction) (mix : i.c+j.c=0) (ni : i.c ≠ 0) : Twins i j := by
  have el := s.equal t p eq mix ni
  have u := s.opposite t p eq
  have nn := (s.mixed_ne.mp ni).1
  have v : i.A^2 * algebraMap ℝ F i.L - j.A^2 * algebraMap ℝ F i.L = 0 := by
    have z := t.norm
    rw [← el] at z
    linear_combination (i.A*j.B-i.B*j.A)*u - i.A^2*z + j.A^2*s.norm
  have vv : i.A^2 = j.A^2 := by
    apply mul_right_cancel₀ (lift_pos (F:=F) s.pos).ne'
    exact sub_eq_zero.mp v
  refine ⟨el,?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp vv with a | a
  · refine Or.inl ⟨a,?_⟩
    rw [← a] at u
    apply mul_left_cancel₀ nn
    linear_combination u
  · refine Or.inr ⟨a,?_⟩
    rw [show j.A = -i.A from by rw [a,neg_neg]] at u
    apply mul_left_cancel₀ nn
    linear_combination -u

theorem Picture.twins (p : Picture D R 0 i j h) (a : Moments i j h) :
    Twins i j ∨ Twins j h ∨ Twins h i := by
  have test {x y z : Edge F} (f : Picture D R 0 x y z)
      (g : Moments x y z) (e : x.fraction = y.fraction) (n : x.c ≠ 0 ∨ y.c ≠ 0) :
      Twins x y := by
    have nx : x.c ≠ 0 := by
      intro ex
      have ny := n.resolve_left (by simpa using ex)
      have c := g.first
      rw [ex,mul_zero,zero_add] at c
      have b := g.base
      rw [ex,zero_add] at b
      have d : y.fraction = z.fraction := by
        apply mul_right_cancel₀ ny
        linear_combination c - z.fraction*b
      have u := f.first.opposite f.second f.left e
      have v := f.second.opposite f.third f.other d
      apply f.right.direct_det
      apply mul_left_cancel₀ (f.second.mixed_ne.mp ny).1
      linear_combination x.A*v - z.A*u
    exact f.first.twins f.second f.left e (f.separate g e nx) nx
  rcases p.at_least with r | r
  · rcases a.tie r with t | t
    · exact Or.inl (test p a t (Or.inl r))
    · exact Or.inr (Or.inr (test p.cycle.cycle a.cycle.cycle t.symm (Or.inr r)))
  · rcases a.cycle.tie r with t | t
    · exact Or.inr (Or.inl (test p.cycle a.cycle t (Or.inl r)))
    · exact Or.inl (test p a t.symm (Or.inr r))

theorem Dynamics.right_twins {l o k X Y z : F}
    (d : Dynamics D 0 l o k X Y z (i.a+j.a+h.a) (i.b+j.b+h.b) (i.c+j.c+h.c))
    (p : Picture D ((X/Y)^2) z i j h) : Twins i j ∨ Twins j h ∨ Twins h i := by
  have hz : z = 0 := by rw [d.toRates.turn,zero_mul,zero_div]
  subst z
  have g := d.speed
  rw [mul_zero,zero_mul] at g
  have ex := (mul_eq_zero.mp g.symm).resolve_left (mul_ne_zero (by norm_num) d.yp.ne')
  exact p.twins (p.moments d.constant (d.varies p) ex)

end Tilt
