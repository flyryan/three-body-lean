import AspectLeading

/-! The equilateral test forces equality. The short-side coefficient excludes it for every positive middle mass. -/
namespace Three.Aspect
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {g : ℝ →+* E} {D : E → E}
  {z w a b s t x y u v : E} {m : Data} {K : Subring E}
open _root_.Three.Stretch


lemma regular_pos (m : Data) (g : ℝ →+* E) (i : a=0 ∨ a=1) :
    0<regular m g a 1 := by
  have h := Jacobi.positive g m.mass_pos
  have u := Jacobi.positive g (mul_pos m.h₁ m.h₂)
  have v := Jacobi.positive g (mul_pos m.h₂ m.h₃)
  have w := Jacobi.positive g (mul_pos m.h₁ m.h₃)
  have j : 0≤a := by rcases i with rfl|rfl <;> norm_num
  unfold regular size2
  positivity

lemma gap_pos (m : Data) (g : ℝ →+* E) : 0<gap m g 0 := by
  have v := Jacobi.positive g (mul_pos m.h₂ m.h₃)
  have w := Jacobi.positive g (mul_pos m.h₁ m.h₃)
  simp only [gap,size2,zero_pow (by decide : 3≠0),zero_pow (by decide : 2≠0),one_pow,
    mul_zero,zero_add,mul_one,sub_zero]
  exact add_pos v w

theorem impossible (m : Data) (i : a=0 ∨ a=1) (k : Umbilic.Rigid g a)
    (e : Umbilic.Rigid g s) (q : Umbilic.Rigid g t) (n : s≠0 ∨ t≠0)
    (j : Vary g u v) (l : Vary g v u) (b : test m g a s t u v=0) : False := by
  have r := specialize (test_poly _ k e q) l b 1
  obtain ⟨D,d,h,_⟩ := j
  have p : u≠0 := fun t => h (by rw [t,d.law.zero])
  rw [cancel_square] at r
  have j := (mul_eq_zero.mp r).resolve_left (pow_ne_zero _ p)
  have w (x : E) : leading m g a s t x=0 :=
    Joint.special d.law h (lead_joint d m k e q (v:=x)) j
  have z := w 1
  have g₁ : gap m g 1=0 := by simp [gap]
  simp only [leading,g₁,one_pow,one_mul,mul_zero,add_zero,zero_pow (by decide : 2≠0),
    zero_add,zero_mul,sub_eq_zero] at z
  have st : s=t := mul_right_cancel₀ (pow_ne_zero 2 (regular_pos m g i).ne') z
  subst t
  have g₀ := w 0
  simp only [leading,zero_pow (by decide : 2≠0),zero_mul,add_zero,zero_add,
    sub_eq_zero] at g₀
  have c := mul_left_cancel₀ (n.elim id id) g₀
  have x := Jacobi.positive g m.h₁
  have y := Jacobi.positive g m.h₂
  have h := gap_pos m g
  exact (pow_lt_pow_left₀ (mul_lt_mul_of_pos_right (lt_add_of_pos_right _ y) h)
    (mul_pos x h).le (by decide : 2≠0)).ne c.symm

end
end Three.Aspect
