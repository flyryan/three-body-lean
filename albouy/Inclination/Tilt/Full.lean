module

public import Tilt.Balance

/-! At finite nonzero R, a full pole of the mixed component is impossible. -/
@[expose] public section
noncomputable section
namespace Tilt
open Place
variable {F : Type} [Field F] [Algebra ℝ F] {P : Place F} {D : Derivation ℤ F F}
  {R w a b c : F} {K : ℝ} {r x y h u : P.k} {n : ℤ} {i j k : Edge F}

theorem Law.full (l : Law D R w K a b c) (g : Ground P) (s : P.Ram D)
    (hr : P.At R 0 r) (nr : r ≠ 0) (hn : n < 0) (hc : P.At c n u)
    (ha : P.Bound a n) (hb : P.Bound b n) : u = 0 := by
  by_contra nu
  have ne := s.pos
  have nc := div_ne_zero (mul_ne_zero (by norm_num : (8:P.k) ≠ 0) nu)
    (by norm_num : (3:P.k) ≠ 0)
  have nd : D R ≠ 0 := by
    intro e
    apply (hc.eightThird.nonzero nc)
    rw [← l.spin, e, mul_zero]
  obtain ⟨m,d,hd,hm⟩ := P.lead nd
  by_cases e : m < 0
  · have dd := g.pole K hr (s.d hd) (by omega)
    have v := (hd.three.bound.mul (ha.sub hb)).down (m:=n+(m-s.e)) (by omega)
    exact mul_ne_zero nu (s.lead_ne e.ne hm) ((hc.mul dd).eq v l.ratio)
  have hw := l.eq₁ hc hd hm (q:=n-m) rfl
  obtain ⟨_,v⟩ := hb
  exact l.no_pole g s hr nr hw (div_ne_zero nc hm) (by omega) v (by omega)

theorem Motion.quiet_two (l : Motion D R w K i j k) (g : Ground P) (s : P.Ram D)
    (v : Vanishing P i x h) (nh : h ≠ 0) (hu : P.At i.a n u) (nu : u ≠ 0) (hn : n < 0)
    (q : Quiet P j n) (q' : Quiet P k n) : False := by
  have r := v.row l.first hu
  have z := l.law.full g s (v.shape l.first) (neg_ne_zero.mpr (pow_ne_zero 2 nh))
    hn ((r.c.add0 q.c).add0 q'.c) ((r.a.add0 q.a).add0 q'.a).bound
    ((r.b.add0 q.b).add0 q'.b).bound
  exact mul_ne_zero nu nh z

theorem Motion.also (l : Motion D R w K i j k) (g : Ground P) (s : P.Ram D)
    (v : Vanishing P i x h) (nh : h ≠ 0) (p : Clean P k) : ∃ y, Vanishing P j y (-h) := by
  rcases v.other l.first l.left l.second g with q | z
  · obtain ⟨m,d,hd,hm,nd⟩ := v.zero.posLead l.first.nz
    obtain ⟨u,hu,nu⟩ := v.lead l.first g hd nd
    exact (l.quiet_two g s v nh hu nu (by omega)
      (q.quiet g (by omega)) (p.quiet g (by omega))).elim
  · exact z

structure Match (P : Place F) (i j : Edge F) (n : ℤ) (u : P.k) : Prop where
  pos : 0 < n
  di : ∃ d, P.At i.d n d ∧ d ≠ 0
  dj : ∃ d, P.At j.d n d ∧ d ≠ 0
  ai : P.At i.a (-3*n) u
  aj : P.At j.a (-3*n) u
  nz : u ≠ 0

theorem Motion.cancel (l : Motion D R w K i j k) (g : Ground P) (s : P.Ram D)
    (v : Vanishing P i x h) (f : Vanishing P j y (-h)) (nh : h ≠ 0) :
    ∃ n u, Match P i j n u := by
  have p := v.no_third f l g
  obtain ⟨n,a,ha,hn,na⟩ := v.zero.posLead l.first.nz
  obtain ⟨m,b,hb,hm,nb⟩ := f.zero.posLead l.second.nz
  obtain ⟨u,hu,nu⟩ := v.lead l.first g ha na
  obtain ⟨z,hz,nz⟩ := f.lead l.second g hb nb
  have ri := v.row l.first hu
  have rj := f.row l.second hz
  rcases lt_trichotomy n m with e|rfl|e
  · exact (l.turn.quiet_two g s f (neg_ne_zero.mpr nh) hz nz (by omega)
      (p.quiet g (by omega)) (ri.down (by omega))).elim
  · have q := p.quiet g (n:=-3*n) (by omega)
    have eq := l.law.full g s (v.shape l.first) (neg_ne_zero.mpr (pow_ne_zero 2 nh))
      (by omega) ((ri.c.add rj.c).add0 q.c)
      ((ri.a.add rj.a).add0 q.a).bound ((ri.b.add rj.b).add0 q.b).bound
    have uz : u=z := by
      apply mul_right_cancel₀ nh
      linear_combination eq
    exact ⟨n,u,hn,⟨a,ha,na⟩,⟨b,hb,nb⟩,hu,hz.change uz.symm,nu⟩
  · exact (l.quiet_two g s v nh hu nu (by omega) (rj.down (by omega))
      (p.quiet g (by omega))).elim

end Tilt
