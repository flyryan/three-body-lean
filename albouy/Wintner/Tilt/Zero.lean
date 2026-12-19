module

public import Tilt.Next

/-! Exclusion of a zero of R. -/
@[expose] public section
noncomputable section
namespace Tilt
open Place
variable {F : Type} [Field F] [Algebra ℝ F] {P : Place F} {D : Derivation ℤ F F}
  {R w a b c : F} {K : ℝ} {x r u : P.k} {n : ℤ} {i j k : Edge F}

theorem Vanishing.alone (v : Vanishing P i x 0) (g : Ground P)
    (f : Turning D R i) (t : Turning D R j) (p : Pair i j) : Clean P j := by
  rcases v.other f p t g with q|⟨z,w⟩
  · exact q
  exact (p.det_ne g v.a (v.b f) w.a (w.b t) (by ring)).elim

theorem Law.small_exact (l : Law D R w K a b c) (g : Ground P) (s : P.Ram D)
    (hr : P.At R (2*s.e) r) (nr : r ≠ 0)
    (vs : ∃ z, P.At (R+i.h^2) (2*n) z ∧ z ≠ 0)
    (hh : P.At i.h s.e (-1/((s.e:P.k)*s.u)))
    (ha : P.At (a-b) (-3*n) u) (nu : u ≠ 0) (hb : P.At b (-3*n) 0)
    (hc : P.At c (s.e-3*n) (u*(-1/((s.e:P.k)*s.u)))) : False := by
  have h := l.small_limit g s hr ha nu hc
  have ny : r+(-1/((s.e:P.k)*s.u))^2 ≠ 0 := by
    intro hz
    have he : (s.e:P.k) ≠ 0 := Int.cast_ne_zero.mpr s.pos.ne'
    have hn := s.nz
    apply g.high l
    field_simp at hz
    linear_combination h - hz
  obtain ⟨z,hz,nz⟩ := vs
  have eq := (hr.add hh.sq).same hz ny nz
  have e := s.d hr
  have dn := s.lead_ne (n:=2*s.e) (by have := s.pos; omega) nr
  have hw := l.eq₁ hc e dn (q:=-3*s.e) (by omega)
  have nt := div_ne_zero (div_ne_zero (mul_ne_zero (by norm_num : (8:P.k) ≠ 0)
    (mul_ne_zero nu (div_ne_zero (neg_ne_zero.mpr one_ne_zero) s.rate_ne))) (by norm_num : (3:P.k) ≠ 0)) dn
  exact l.small_size g s hr hw nt (hb.shift (by omega)) h

set_option maxHeartbeats 800000 in
theorem Motion.zero_R (l : Motion D R w K i j k) (g : Ground P) (s : P.Ram D)
    (v : Vanishing P i x 0) : False := by
  have et := s.pos
  have p := v.alone g l.first l.second l.left
  have q := v.alone g l.first l.third l.right
  obtain ⟨n,d,hd,hn,nd⟩ := v.zero.posLead l.first.nz
  obtain ⟨u,hu,nu⟩ := v.lead l.first g hd nd
  have ri := v.row l.first hu
  have pj := p.quiet g (n:=-3*n) (by omega)
  have qk := q.quiet g (n:=-3*n) (by omega)
  have hb := ((ri.b.add0 pj.b).add0 qk.b).change (b:=0) (by ring)
  have ha := ((hu.add0 pj.a).add0 qk.a).sub0 hb
  have dh : P.At (D i.h) 0 (-1) := (v.dh l.first).change (by ring)
  have hh := s.first v.slope dh
  have hv := (hd.sq.flip l.first.sh).divMul (v.a.pow0 2) (pow_ne_zero _ v.nz) (q:=2*n) (by omega)
  have nv := div_ne_zero (pow_ne_zero 2 nd) (pow_ne_zero 2 v.nz)
  have hi := (hu.exact_mul hh (q:=s.e-3*n) (by omega)).flip l.first.ch.symm
  by_cases e : 3*n ≤ s.e
  · have hr := (hv.subLater hh.sq (by omega)).flip (add_sub_cancel_right _ _)
    obtain ⟨he,hc⟩ := l.law.small_competition g s hr nv hn e ha nu hb
    have hs := l.small_error g s p q hr hn he (hi.shift (by omega)) hc
    exact l.law.small_fast g s hr nv (by omega) ha nu (hs.shift (by omega)) (by omega)
  have hc := (hi.add0 (p.quiet g (n:=s.e-3*n) (by omega)).c).add0
    (q.quiet g (n:=s.e-3*n) (by omega)).c
  obtain ⟨m,r,hr,hm,nr⟩ := ((v.shape l.first).change (b:=0) (by ring)).posLead l.law.nz
  rcases lt_trichotomy m (2*s.e) with h|h|h
  · exact l.law.small_fast g s hr nr h ha nu hc hm
  · exact l.law.small_exact g s (hr.shift h) nr ⟨_,hv,nv⟩ hh ha nu hb hc
  · exact l.law.small_slow g s hr h ha nu hc

end Tilt
