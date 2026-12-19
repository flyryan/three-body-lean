module

public import Tilt.Infinity

/-! The finite label chart. Two vanishing edge lengths force opposite slopes. -/
@[expose] public section
noncomputable section
namespace Tilt
open Place

variable {F : Type} [Field F] [Algebra ℝ F] {P : Place F} {D : Derivation ℤ F F}
  {R w : F} {K : ℝ} {i j k : Edge F} {x y h u : P.k} {m n : ℤ}

structure Clean (P : Place F) (j : Edge F) : Prop where
  A : P.Bound j.A 0
  B : P.Bound j.B 0
  d : ∃ y, P.At j.d 0 y ∧ y ≠ 0

theorem Clean.quiet (q : Clean P j) (g : Ground P) (hn : n < 0) : Quiet P j n := by
  obtain ⟨_,a⟩ := q.A
  obtain ⟨_,b⟩ := q.B
  obtain ⟨_,d,hd⟩ := q.d
  exact (g.reg_row a b d hd).down hn

structure Vanishing (P : Place F) (i : Edge F) (x h : P.k) : Prop where
  a : P.At i.A 0 x
  nz : x ≠ 0
  slope : P.At i.h 0 h
  zero : P.At i.d 0 0

theorem vanish_of (g : Ground P) (t : Turning D R i)
    (ha : P.At i.A 0 x) (hb : P.At i.B 0 y)
    (hd : P.At i.d 0 0) (hr : P.At R 0 u) : ∃ h, Vanishing P i x h := by
  have eq := (t.sq_at ha hb hr).unique (by simpa using hd.pow0 2)
  have nx : x ≠ 0 := by
    intro e
    apply g.nz t.pos.ne'
    rw [← t.norm_at g ha hb,e]
    simpa [e] using eq
  exact ⟨y/x,ha,nx,hb.div0 ha nx,hd⟩

namespace Vanishing

theorem b (v : Vanishing P i x h) (t : Turning D R i) : P.At i.B 0 (h*x) := by
  simpa [Edge.h,t.an] using v.slope.smul v.a

theorem circle (v : Vanishing P i x h) (t : Turning D R i) (g : Ground P) :
    x^2*(1+h^2) = g.real i.L :=
  ((v.a.pow0 2).smul (P.one.add (v.slope.pow0 2))).eq (g.lift _) t.nh

theorem nf (v : Vanishing P i x h) (t : Turning D R i) (g : Ground P) : 1+h^2 ≠ 0 :=
  right_ne_zero_of_mul (show x^2*(1+h^2) ≠ 0 by rw [v.circle t g]; exact g.nz t.pos.ne')

theorem contact (v : Vanishing P i x h) (t : Turning D R i) : P.At (R+i.h^2) 0 0 := by
  have e := ((v.zero.pow0 2).flip t.sh).divMul (v.a.pow0 2) (pow_ne_zero _ v.nz) (q:=0)
    (by omega)
  simpa using e

theorem shape (v : Vanishing P i x h) (t : Turning D R i) : P.At R 0 (-(h^2)) := by
  simpa using (v.contact t).sub (v.slope.pow0 2)

theorem other (v : Vanishing P i x h) (t : Turning D R i) (p : Pair i j)
    (s : Turning D R j) (g : Ground P) :
    Clean P j ∨ ∃ y, Vanishing P j y (-h) := by
  obtain ⟨⟨y,ay⟩,⟨z,bz⟩⟩ := p.reg t g v.a (v.b t)
  obtain ⟨d,ad,-⟩ := (s.sq_at ay bz (v.shape t)).boundPow
  by_cases nz : d ≠ 0
  · exact .inl ⟨ay.bound,bz.bound,d,ad,nz⟩
  obtain ⟨r,w⟩ := vanish_of g s ay bz (ad.change (not_ne_iff.mp nz)) (v.shape t)
  have e : r^2 = h^2 := neg_injective ((w.shape s).unique (v.shape t))
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with he|he
  · exfalso
    apply p.det_ne g v.a (v.b t) w.a (w.b s)
    rw [he]; ring
  · exact .inr ⟨y,he ▸ w⟩

theorem no_third (v : Vanishing P i x h) (w : Vanishing P j y (-h))
    (m : Motion D R w₀ K i j k) (g : Ground P) : Clean P k := by
  rcases v.other m.first m.right m.third g with hk|⟨z,f⟩
  · exact hk
  exfalso
  apply m.other.det_ne g w.a (w.b m.second) f.a (f.b m.third)
  ring

theorem dh (v : Vanishing P i x h) (t : Turning D R i) : P.At (D i.h) 0 (-(1+h^2)) :=
  (P.one.add (v.slope.pow0 2)).neg.flip t.dh.symm

theorem derivative (v : Vanishing P i x h) (t : Turning D R i) :
    P.At (D (i.h^2)) 0 (-(2*h*(1+h^2))) := by
  rw [sq,D.leibniz,smul_eq_mul]
  exact ((v.slope.smul (v.dh t)).add (v.slope.smul (v.dh t))).change (by ring)

theorem lead (v : Vanishing P i x h) (t : Turning D R i) (g : Ground P)
    (hd : P.At i.d n u) (hu : u ≠ 0) :
    ∃ a, P.At i.a (-3*n) a ∧ a ≠ 0 :=
  ⟨_,(g.weight hd hu).mul0 (v.a.pow0 2),
   mul_ne_zero (div_ne_zero (neg_ne_zero.mpr (g.nz t.mass.ne')) (pow_ne_zero 3 hu))
     (pow_ne_zero 2 v.nz)⟩

theorem row (v : Vanishing P i x h) (t : Turning D R i)
    (ha : P.At i.a n u) : Row P i n u (u*h^2) (u*h) :=
  ⟨ha, (ha.mul0 (v.slope.pow0 2)).flip t.bh.symm, (ha.mul0 v.slope).flip t.ch.symm⟩

end Vanishing
end Tilt
