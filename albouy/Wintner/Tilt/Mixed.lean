module

public import Tilt.Difference

/-! At a tied pair the mixed component has order e - 5n. In the ratio equation
the product on the left then starts strictly earlier than the product on the right. -/
@[expose] public section
noncomputable section
namespace Tilt
open Place
variable {F : Type} [Field F] [Algebra ℝ F] {P : Place F} {D : Derivation ℤ F F}
  {R w : F} {K : ℝ} {x y h u z : P.k} {n : ℤ} {i j k : Edge F}

theorem Match.mixed (a : Match P i j n u) (v : Vanishing P i x h)
    (f : Vanishing P j y (-h)) (l : Motion D R w K i j k) (g : Ground P)
    (s : P.Ram D) (hm : 2*n < s.e) (hv : P.At (cut R i) (2*n) z) (nz : z ≠ 0)
    (nh : h ≠ 0) : ∃ c, P.At (i.c+j.c+k.c) (s.e-5*n) c ∧ c ≠ 0 := by
  have hn := a.pos
  obtain ⟨-,eq,-⟩ := a.tie v f l g s hm hv
  have q := third_small l g v f s eq
  have dh := a.difference v f l g s hm hv nz
  have hj := (v.slope.add f.slope).change (add_neg_cancel h)
  have dj := (v.dh l.first).add (f.dh l.second)
  have e := s.first hj (dj.flip (map_add D i.h j.h).symm)
  have cc := ((dh.mul0 v.slope).addLater (a.aj.mul e) (by omega)).add0 (q.down (by omega))
  have id : (i.a-j.a)*i.h+j.a*(i.h+j.h)+k.c=i.c+j.c+k.c := by
    rw [l.first.ch,l.second.ch]; ring
  refine ⟨_,cc.flip id,mul_ne_zero (div_ne_zero ?_ (mul_ne_zero s.rate_ne nz)) nh⟩
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) a.nz) nh) (v.nf l.first g)

theorem Motion.double (l : Motion D R w K i j k) (g : Ground P) (s : P.Ram D)
    (v : Vanishing P i x h) (f : Vanishing P j y (-h)) (nh : h ≠ 0) : False := by
  obtain ⟨n,u,a⟩ := l.cancel g s v f nh
  have hn := a.pos
  have hm := a.less v f l g s nh
  obtain ⟨d,hd,nd⟩ := v.cofactor l.first a.di
  obtain ⟨c,hc,nc⟩ := a.mixed v f l g s hm hd nd nh
  have hr := v.shape l.first
  have dr := v.displacement s l.first hd hm
  have ddr := v.second s l.first hd (by omega)
  have ex := g.pole K hr ddr (by omega)
  have lhs := hc.mul ex
  have rhs := dr.three.mul (a.tensor v f l g).1
  exact lhs.ne_of_lt rhs (mul_ne_zero nc (s.dd_ne (by omega) (by omega) nd))
    (by omega) l.law.ratio

theorem Motion.unit (l : Motion D R w K i j k) (g : Ground P) (s : P.Ram D)
    (v : Vanishing P i x h) (nh : h ≠ 0) : False := by
  rcases v.other l.first l.right l.third g with c | ⟨y,f⟩
  · obtain ⟨z,q⟩ := l.also g s v nh c
    exact l.double g s v q nh
  · exact l.swap.double g s v f nh

end Tilt
