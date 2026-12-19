module

public import Tilt.Rows

/-! The label components cannot have poles above a vanishing edge. -/
@[expose] public section
noncomputable section
namespace Tilt
open Place

variable {F : Type} [Field F] [Algebra ℝ F] {P : Place F} {D : Derivation ℤ F F}
  {R w : F} {K : ℝ} {i j k : Edge F} {x y : P.k} {m n : ℤ}

theorem Turning.pole_norm (t : Turning D R i) (g : Ground P)
    (ha : P.At i.A n x) (hb : P.At i.B n y) (hn : n < 0) : x^2+y^2 = 0 :=
  (ha.sq.add hb.sq).eq ((g.lift _).down (by omega)) t.norm

theorem Turning.pole_both (t : Turning D R i) (g : Ground P)
    (ha : P.At i.A n x) (hn : n < 0) (hx : x ≠ 0) :
    ∃ y, P.At i.B n y ∧ y ≠ 0 := by
  obtain ⟨m,y,hb,hy⟩ := P.lead t.bn
  rcases lt_trichotomy m n with h|rfl|h
  · have eq := t.pole_norm g (ha.down h) hb (h.trans hn)
    simp [hy] at eq
  · exact ⟨y,hb,hy⟩
  · have eq := t.pole_norm g ha (hb.down h) hn
    simp [hx] at eq

theorem Ground.pole_linear (g : Ground P) (hx : x ≠ 0) (he : x^2+y^2=0)
    (p q : ℝ) (hq : q ≠ 0) : g.real p * x - g.real q * y ≠ 0 := by
  intro e
  have ne : p^2+q^2 ≠ 0 := by positivity
  apply mul_ne_zero (g.nz ne) (pow_ne_zero 2 hx)
  rw [map_add,map_pow,map_pow]
  linear_combination (g.real p*x + g.real q*y)*e + (g.real q)^2*he

theorem Pair.pole_row (h : Pair i j) (t : Turning D R i) (u : Turning D R j) (g : Ground P)
    (hd : P.At i.d 0 0) (ha : P.At i.A n x) (hb : P.At i.B n y)
    (hn : n < 0) (hx : x ≠ 0) (hy : y ≠ 0) (hm : m < 2*n) : Quiet P j m := by
  obtain ⟨p,q,hq,eq,f⟩ := h.coord t
  have ja := (((g.lift p).smul ha).sub ((g.lift q).smul hb)).flip eq.symm
  have jb := (((g.lift q).smul ha).add ((g.lift p).smul hb)).flip f.symm
  have nj := g.pole_linear hx (t.pole_norm g ha hb hn) p q hq
  have jd := (ha.mul jb).add (hb.mul ja)
  obtain ⟨d,nd,ed⟩ := h.det
  have id : i.A^2*j.d^2 =
      j.A^2*i.d^2 + algebraMap ℝ F d * (i.A*j.B + i.B*j.A) := by
    rw [u.sq,t.sq,← ed]
    ring
  have e := ((ja.sq.mul0 (hd.pow0 2)).add ((g.lift d).smul
    (jd.shift (m:=2*n) (by omega)))).flip id.symm
  have nz : x * (g.real q*x + g.real p*y) + y * (g.real p*x - g.real q*y) ≠ 0 := by
    have eqn : x * (g.real q*x + g.real p*y) + y * (g.real p*x - g.real q*y) =
        2*y*(g.real p*x - g.real q*y) := by
      linear_combination g.real q * t.pole_norm g ha hb hn
    rw [eqn]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hy) nj
  have v := e.divMul ha.sq (pow_ne_zero 2 hx) (q:=0) (by omega)
  obtain ⟨r,hr,nr⟩ := v.sqNZ (by
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_add]
    exact div_ne_zero (mul_ne_zero (g.nz nd) nz) (pow_ne_zero _ hx))
  exact (g.row ja jb hr nr).down (by omega)

theorem Motion.pole (s : Motion D R w K i j k) (g : Ground P)
    (hd : P.At i.d 0 0) (ha : P.At i.A n x) (hn : n < 0) (hx : x ≠ 0)
    (tame : P.Tangent D ∨ Nonempty (P.Ram D)) : False := by
  obtain ⟨y,hb,hy⟩ := s.first.pole_both g ha hn hx
  have tg : P.Tangent D := by
    rcases tame with h | g
    · exact h
    obtain ⟨r⟩ := g
    exact ((r.d ha).ne_of_lt hb (r.lead_ne hn.ne hx) (by have := r.pos; omega)
      s.first.dA).elim
  have id : R*i.A^2 = i.d^2-i.B^2 := by rw [s.first.sq,add_sub_cancel_right]
  have hr := ((hd.pow0 2).down (m:=2*n) (by omega)).sub hb.sq
  have hr₀ := (hr.flip id.symm).mul_eq ha.sq (pow_ne_zero 2 hx) (q:=0) (by omega)
  have hr₁ : P.At R 0 1 :=
    hr₀.change (b:=1) (by
      rw [div_eq_iff (pow_ne_zero 2 hx)]
      linear_combination - s.first.pole_norm g ha hb hn)
  have dr := tg.congr hr₁ P.one ((P.zero 0).flip D.map_one_eq_zero.symm)
  have ddr := tg.stable dr
  obtain ⟨m,d,hid,hm,nd⟩ := hd.posLead s.first.nz
  have ri := g.row ha hb hid nd
  have rj := s.left.pole_row s.first s.second g hd ha hb hn hx hy (m:=2*n-3*m) (by omega)
  have rk := s.right.pole_row s.first s.third g hd ha hb hn hx hy (m:=2*n-3*m) (by omega)
  have hc := (ri.c.add0 rj.c).add0 rk.c
  have hab := ((ri.a.add0 rj.a).add0 rk.a).sub ((ri.b.add0 rj.b).add0 rk.b)
  have hu := ddr.sub (hr₁.sub (g.lift K)).eight
  have e := (hc.mul0 hu).eq (dr.three.smul hab) s.law.ratio
  have nc := mul_ne_zero (div_ne_zero (neg_ne_zero.mpr (g.nz s.first.mass.ne'))
    (pow_ne_zero 3 nd)) (mul_ne_zero hx hy)
  have nk := g.high s.law
  simp [nc] at e
  exact nk (sub_eq_zero.mp e).symm

theorem Motion.reg (s : Motion D R w K i j k) (g : Ground P)
    (hd : P.At i.d 0 0) (tame : P.Tangent D ∨ Nonempty (P.Ram D)) :
    P.Bound i.A 0 ∧ P.Bound i.B 0 := by
  rcases P.integral i.A with ⟨x,hx⟩|⟨n,x,hx,hn,nz⟩
  · refine ⟨hx.bound,?_⟩
    have e : i.B^2 = algebraMap ℝ F i.L - i.A^2 := by
      rw [← s.first.norm,add_sub_cancel_left]
    obtain ⟨y,hb,-⟩ := (((g.lift _).sub (hx.pow0 2)).flip e.symm).boundPow
    exact hb.bound
  · exact (s.pole g hd hx hn nz tame).elim

end Tilt
