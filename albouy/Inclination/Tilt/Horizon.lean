module

public import Tilt.Balance

/-! The size equation restricts the possible orders at a pole of R. -/
@[expose] public section
noncomputable section
namespace Tilt
open Place
variable {F : Type} [Field F] [Algebra ℝ F] {P : Place F} {D : Derivation ℤ F F}
  {R w a b c : F} {K : ℝ} {r β : P.k} {n : ℤ} {i j : Edge F}

theorem Law.horizon (l : Law D R w K a b c) (g : Ground P) (s : P.Ram D)
    (hr : P.At R (-2*s.e) r) (nr : r ≠ 0)
    (hb : P.At b (-3*n) β) (nb : β ≠ 0) (ha : P.At (a-b) (-3*n) (-β)) :
    3*n=s.e ∨ 3*n=5*s.e := by
  have he := s.pos
  have h := g.singular K s hr (by omega)
  have nz := s.dd_ne (n:=-2*s.e) (by omega) (by omega) nr
  have hw := l.eq₂ ha h nz (q:=4*s.e-3*n) (by omega)
  have eq := l.balance g s hr hw (by omega) (hb.shift (by omega))
  have ne : (s.e : P.k) ≠ 0 := Int.cast_ne_zero.mpr he.ne'
  have nu := s.nz
  push_cast at eq
  field_simp at eq
  have fact : (3*(n:P.k) - s.e) * (3*(n:P.k) - 5*s.e) = 0 := by
    apply mul_left_cancel₀ (show (8:P.k)*β ≠ 0 from mul_ne_zero (by norm_num) nb)
    rw [mul_zero]
    linear_combination eq
  rcases mul_eq_zero.mp fact with f|f
  · left; exact_mod_cast (sub_eq_zero.mp f)
  · right; exact_mod_cast (sub_eq_zero.mp f)

theorem Pair.pole_other (p : Pair i j) (t : Turning D R i) (u : Turning D R j)
    (g : Ground P) (s : P.Ram D) (ha : P.At i.A 0 0) (hb : P.At i.B 0 β)
    (hr : P.At R (-2*s.e) r) (nr : r ≠ 0) :
    P.Bound j.a (3*s.e) ∧ P.Bound j.b (3*s.e) ∧ P.Bound j.c (3*s.e) := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := p.reg t g ha hb
  have nx : x ≠ 0 := by
    intro e
    exact p.det_ne g ha hb hx hy (by rw [e]; ring)
  have he := s.pos
  have v := ((hr.mul0 (hx.pow0 2)).addLater (hy.pow0 2) (by omega)).flip u.sq.symm
  obtain ⟨m,d,hd,nd⟩ := P.lead u.nz
  have eq := v.same hd.sq (mul_ne_zero nr (pow_ne_zero 2 nx)) (pow_ne_zero 2 nd)
  have w := g.row hx hy hd nd
  exact ⟨w.a.bound.weaken (by omega),w.b.bound.weaken (by omega),w.c.bound.weaken (by omega)⟩

theorem pole_rate (g : Ground P) (s : P.Ram D) (t : Turning D R i)
    (ha : P.At i.A 0 0) (hb : P.At i.B 0 β) (hd : P.At i.d 0 0) :
    β ≠ 0 ∧ P.At i.A s.e (β / (s.e*s.u)) ∧ P.At i.h (-s.e) (s.e*s.u) ∧
    P.At R (-2*s.e) (-((s.e:P.k)*s.u)^2) := by
  have nb : β ≠ 0 := by
    intro e
    apply g.nz t.pos.ne'
    rw [← t.norm_at g ha hb,e]; ring
  have v := s.first ha (hb.flip t.dA.symm)
  have nv := div_ne_zero nb s.rate_ne
  have r := (hb.exact_div v nv (q:=-s.e) (by omega)).change (b:=(s.e:P.k)*s.u) (by
    have h := s.rate_ne
    field_simp)
  have e := ((hd.pow0 2).sub (hb.pow0 2)).flip (show i.d^2-i.B^2 = R*i.A^2 by
    rw [t.sq,add_sub_cancel_right])
  refine ⟨nb,v,r,((e.mul_eq v.sq (pow_ne_zero 2 nv) (q:=-2*s.e) (by omega))).change ?_⟩
  have := s.rate_ne
  field_simp
  ring

end Tilt
