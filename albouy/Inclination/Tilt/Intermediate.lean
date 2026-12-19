module

public import Tilt.Change

/-! No nonzero component of angular momentum along the instantaneous
normal is possible when the in-plane component is also nonzero. -/
@[expose] public section
noncomputable section
namespace Tilt
open scoped Matrix

variable {F : Type} [Field F] [Algebra ℝ F] [LinearOrder F] [IsStrictOrderedRing F]
  {D : Derivation ℤ F F} {m l o k X Y z : F} {i j h : Edge F}

theorem Dynamics.exclusion (d : Dynamics D m l o k X Y z
    (i.a+j.a+h.a) (i.b+j.b+h.b) (i.c+j.c+h.c))
    (p : Picture D ((X/Y)^2) z i j h)
    (hm : m ≠ 0) (K : ℝ) (ck : algebraMap ℝ F K = (m^2+l^2)/m^2) : False := by
  have x := d.xp
  have y := d.yp
  have lpos := d.lp
  have high : 1 < K := by
    by_contra! e
    have ne : algebraMap ℝ F K ≤ 1 := by
      rcases e.eq_or_lt with u | u
      · rw [u,map_one]
      simpa using (lift_lt (F:=F) u).le
    rw [ck,div_le_iff₀ (sq_pos_of_ne_zero hm)] at ne
    linarith only [ne,sq_pos_of_pos lpos]
  have r := d.toRates
  have n := r.nonzero hm
  apply eliminate (D:=changeRate D z) (w:=m^2/Y) (fun t => by
    rw [changeRate_eq,d.constant t,mul_zero]) high (by positivity) (by positivity)
    (p.first.changing n) (p.second.changing n) (p.third.changing n)
    p.first.length p.second.length p.third.length p.left p.right p.other p.sa p.sb
  · rw [r.shape_d hm]
    field_simp
    linear_combination 4*d.speed
  · rw [r.shape_dd hm,ck,d.ddx,d.ddy]
    field_simp
    ring
  · rw [r.width_dd hm,r.width_d hm,r.shape_d hm,ck,d.ddy]
    field_simp
    ring

variable [Roots F] {M : System} {q v : Q F} {e f n : V F}

theorem Projected.right (p : Projected D M q v e f n m l o k)
    {r : ℝ} (hr : m^2 = algebraMap ℝ F r * (m^2+l^2)) : m = 0 := by
  by_contra hm
  obtain ⟨X,Y,A,B,z,s⟩ := p.shape
  exact s.dynamics.exclusion s.picture hm (1/r) (by
    rw [map_div₀,map_one]
    have rpos : 0 < m^2+l^2 := by have := p.frame.lp; positivity
    have rn := left_ne_zero_of_mul (hr ▸ pow_ne_zero 2 hm)
    field_simp
    exact hr)

end Tilt
