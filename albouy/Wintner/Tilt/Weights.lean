module

public import Tilt.Right

/-! The three moments of the mixed force, and separation of its weights. -/
@[expose] public section
noncomputable section
namespace Tilt
variable {F : Type} [Field F] [Algebra ℝ F] [LinearOrder F] [IsStrictOrderedRing F]
  {D : Derivation ℤ F F} {R : F} {i j h : Edge F}

structure Moments (i j h : Edge F) : Prop where
  base : i.c+j.c+h.c = 0
  first : i.fraction*i.c+j.fraction*j.c+h.fraction*h.c = 0
  second : i.fraction^2*i.c+j.fraction^2*j.c+h.fraction^2*h.c = 0

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem Moments.cycle (s : Moments i j h) : Moments j h i :=
  ⟨by rw [add_comm,← add_assoc]; exact s.base,
    by rw [add_comm,← add_assoc]; exact s.first,by rw [add_comm,← add_assoc]; exact s.second⟩

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem Moments.tie (s : Moments i j h) (n : i.c ≠ 0) :
    i.fraction = j.fraction ∨ i.fraction = h.fraction := by
  have g : (i.fraction - j.fraction)*(i.fraction - h.fraction)*i.c = 0 := by
    linear_combination s.second - (j.fraction+h.fraction)*s.first + j.fraction*h.fraction*s.base
  simpa only [mul_eq_zero,sub_eq_zero] using ((mul_eq_zero.mp g).resolve_right n)

theorem Picture.moments (p : Picture D R 0 i j h)
    (hc : Kills D ℝ) (hr : D R ≠ 0) (c : i.c+j.c+h.c = 0) :
    Moments i j h := by
  have a := p.first.cross_d hc
  have b := p.second.cross_d hc
  have k := p.third.cross_d hc
  have f : i.fraction*i.c+j.fraction*j.c+h.fraction*h.c = 0 := by
    have g := congrArg D c
    rw [map_add,map_add,a,b,k,map_zero] at g
    apply mul_left_cancel₀ hr
    linear_combination -2*g/3
  have u := congrArg D f
  rw [map_add,map_add,D.leibniz,D.leibniz,D.leibniz,p.first.fraction_d,
    p.second.fraction_d,p.third.fraction_d,a,b,k,map_zero] at u
  simp only [smul_eq_mul] at u
  refine ⟨c,f,?_⟩
  apply mul_left_cancel₀ hr
  linear_combination -2*u/5

theorem Side.mixed_ne (s : Side D R 0 i) :
    i.c ≠ 0 ↔ i.A ≠ 0 ∧ i.B ≠ 0 := by
  have g : i.weight ≠ 0 := div_ne_zero
    (neg_ne_zero.mpr (lift_pos s.mass).ne') (pow_ne_zero _ s.length.ne')
  rw [Edge.c,mul_ne_zero_iff,and_iff_right g,mul_ne_zero_iff]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem Pair.direct_det (p : Pair i j) : i.A*j.B-i.B*j.A ≠ 0 := by
  obtain ⟨x,h,e⟩ := p.det
  exact e.symm ▸ (map_ne_zero _).mpr h

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem Pair.direct_dot (p : Pair i j) : i.A*j.A+i.B*j.B ≠ 0 := by
  obtain ⟨x,h,e⟩ := p.dot
  exact e.symm ▸ (map_ne_zero _).mpr h

theorem Picture.at_least (p : Picture D R 0 i j h) : i.c ≠ 0 ∨ j.c ≠ 0 := by
  rw [p.first.mixed_ne,p.second.mixed_ne]
  by_contra! e
  have d := p.left.direct_det
  have o := p.left.direct_dot
  by_cases a : i.A = 0 <;> by_cases b : j.A = 0
  · simp [a,b] at d
  · simp [a,e.2 b] at o
  · simp [e.1 a,b] at o
  · simp [e.1 a,e.2 b] at d

theorem Side.opposite (s : Side D R 0 i) (t : Side D R 0 j)
    (p : Pair i j) (g : i.fraction = j.fraction) : i.A*j.B+i.B*j.A = 0 := by
  apply mul_left_cancel₀ p.direct_det
  have f := (div_eq_div_iff (pow_ne_zero 2 s.length.ne') (pow_ne_zero 2 t.length.ne')).mp g
  rw [s.sq,t.sq] at f
  linear_combination f

theorem Picture.separate (p : Picture D R 0 i j h) (a : Moments i j h)
    (tie : i.fraction = j.fraction) (n : i.c ≠ 0) : i.c + j.c = 0 := by
  have diff : i.fraction ≠ h.fraction := by
    intro eq
    apply p.other.direct_det
    apply mul_left_cancel₀ (p.first.mixed_ne.mp n).1
    linear_combination j.A*(p.first.opposite p.third p.right eq) -
      h.A*(p.first.opposite p.second p.left tie)
  apply mul_left_cancel₀ (sub_ne_zero.mpr diff)
  have u := a.first
  rw [← tie] at u
  linear_combination u - h.fraction*a.base

end Tilt
