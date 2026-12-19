module

public import Tilt.Force

/-! Passing from a noncollinear configuration to the ordered three edges. -/
@[expose] public section
noncomputable section
namespace Tilt
open scoped Matrix

variable {F : Type} [Field F] [Algebra ℝ F] [LinearOrder F] [IsStrictOrderedRing F]
  {D : Derivation ℤ F F} {M : System} {q v : Q F} {e f n A B : V F}
  {m l o k X Y R z : F} {i j h : Edge F}

structure Side (D : Derivation ℤ F F) (R z : F) (i : Edge F) : Prop where
  dA : D i.A = z*i.B
  dB : D i.B = -z*i.A
  norm : i.A^2+i.B^2 = algebraMap ℝ F i.L
  pos : 0 < i.L
  mass : 0 < i.μ
  length : 0 < i.d
  sq : i.d^2 = R*i.A^2+i.B^2

structure Picture (D : Derivation ℤ F F) (R z : F) (i j h : Edge F) : Prop where
  first : Side D R z i
  second : Side D R z j
  third : Side D R z h
  left : Pair i j
  right : Pair i h
  other : Pair j h
  sa : i.A+j.A+h.A=0
  sb : i.B+j.B+h.B=0

omit [IsStrictOrderedRing F] in
theorem Picture.cycle (p : Picture D R z i j h) : Picture D R z j h i :=
  ⟨p.second,p.third,p.first,p.other,p.left.rev,p.right.rev,
    by rw [add_comm,← add_assoc]; exact p.sa, by rw [add_comm,← add_assoc]; exact p.sb⟩

structure Rates (D : Derivation ℤ F F) (m l o k X Y z : F) : Prop where
  constant : Kills D ℝ
  lp : 0 < l
  xp : 0 < X
  yp : 0 < Y
  dm : D m = 0
  dl : D l = 0
  kl : l = k*Y^2
  om : m = o*Y^2
  dz : z = o*X/(2*Y)

structure Dynamics (D : Derivation ℤ F F) (m l o k X Y z a b c : F) : Prop
    extends Rates D m l o k X Y z where
  horizontal : D (D X) - X*z^2 = X/Y^3*a
  vertical : D (D Y) - Y*z^2 + 2*o*(X*z) - (o^2+k^2)*Y = Y/Y^3*b
  mixed : -(2*D Y*z+Y*D z)+2*o*D X + D o*X = Y/Y^3*c

structure Shape (D : Derivation ℤ F F) (M : System) (q v : Q F)
    (e f n A B : V F) (m l o k X Y z : F) [Roots F] : Prop where
  site : Projected D M q v e f n m l o k
  basis : Label M A B
  xx : comp q e = X • A
  yy : comp q f = Y • B
  rates : Rates D m l o k X Y z
  dA : diffV D A = z • B
  dB : diffV D B = -z • A

variable [Roots F]

theorem Projected.shape (p : Projected D M q v e f n m l o k) :
    ∃ X Y A B z, Shape D M q v e f n A B m l o k X Y z := by
  obtain ⟨X,Y,xp,yp,A,B,lab,xx,yy,kl,om⟩ := p.scaled
  obtain ⟨db,da⟩ := p.full lab yp xx yy kl
  exact ⟨X,Y,A,B,_,p,lab,xx,yy,⟨p.path.constant,p.frame.lp,xp,yp,p.frame.dm,
    p.frame.dl,kl,om,rfl⟩,da,db⟩

namespace Shape
variable (s : Shape D M q v e f n A B m l o k X Y z)
include s

theorem side (a b : Idx) (u : a ≠ b) :
    Side D ((X/Y)^2) z (M.bond A B (lengths q Y) a b) := by
  have pa := M.pos a
  have pb := M.pos b
  have pg := M.gpos
  refine ⟨?_,?_,s.basis.norm _ u,?_,?_,?_,
    shape_dist s.site.frame.basis s.site.inside s.rates.yp s.xx s.yy a b⟩
  · simp only [System.bond,map_sub,mul_sub,show D (A a) = z*B a from congrFun s.dA a,
      show D (A b) = z*B b from congrFun s.dA b]
  · simp only [System.bond,map_sub,mul_sub,show D (B a) = -z*A a from congrFun s.dB a,
      show D (B b) = -z*A b from congrFun s.dB b]
  · simp only [System.bond]; positivity
  · simp only [System.bond]; positivity
  · exact div_pos (len_pos (sub_ne_zero.mpr (s.site.path.apart a b u))) s.rates.yp

theorem picture :
    Picture D ((X/Y)^2) z (M.bond A B (lengths q Y) 0 1)
      (M.bond A B (lengths q Y) 1 2) (M.bond A B (lengths q Y) 2 0) := by
  refine ⟨s.side 0 1 (by decide),s.side 1 2 (by decide),s.side 2 0 (by decide),
    s.basis.prop _ (by decide) (by decide) (by decide),
    Pair.rev (s.basis.prop _ (by decide) (by decide) (by decide)),
    s.basis.prop _ (by decide) (by decide) (by decide),?_,?_⟩ <;>
    simp only [System.bond] <;> ring

end Shape
end Tilt
