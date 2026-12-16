module

public import ThreeBody.SpatialSideSystem

/-! # Comparison of the three rows and their Newtonian coefficients -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Sides

variable {x y z u v w : Row} {p q : Shape} {d l : Trace}
  {T i j k r : ℝ} {m n : ℕ}

lemma Close.lower (h : Close n x y) (hm : m ≤ n) : Close m x y :=
  ⟨h.s.lower hm,h.h.lower hm,h.v.lower hm⟩

lemma Close.symm (h : Close n x y) : Close n y x :=
  ⟨h.s.symm,h.h.symm,h.v.symm⟩

lemma Close.trans (h : Close n x y) (k : Close n y z) : Close n x z :=
  ⟨h.s.trans k.s,h.h.trans k.h,h.v.trans k.v⟩

lemma Rows.sizes (h : Rows n p q) : Three n p q := ⟨h.a.s,h.b.s,h.c.s⟩

lemma Three.lower (h : Three n p q) (hm : m ≤ n) : Three m p q :=
  ⟨h.a.lower hm,h.b.lower hm,h.c.lower hm⟩

lemma middle (hx : Same n x.s u.s) (hy : Same n y.s v.s) (hz : Same n z.s w.s) :
    Same n (mid x y z) (mid u v w) :=
  ((hz.sub hx).sub hy).scale _

lemma almost (hx : Close n x u) (hy : Close n y v) (hz : Close n z w) :
    Same n (changeMid x y z) (changeMid u v w) :=
  (hz.h.sub hx.h).sub hy.h

lemma main_coeff (T i : ℝ) (hx : Same n x.s u.s) (hz : Same n z.s w.s)
    (px : 0 < x.s 0) (pz : 0 < z.s 0) :
    Same n (along T i x z) (along T i u w) :=
  ((hx.gravity px).scale _).add (((hx.gravity px).sub (hz.gravity pz)).scale _)

lemma cross_coeff (i : ℝ) (hy : Same n y.s v.s) (hz : Same n z.s w.s)
    (py : 0 < y.s 0) (pz : 0 < z.s 0) :
    Same n (across i y z) (across i v w) :=
  ((hy.gravity py).sub (hz.gravity pz)).scale _

lemma forces (hx : Same n x.s u.s) (hy : Same n y.s v.s) (hz : Same n z.s w.s)
    (ha : Same n (along T i x z) (along T r u w))
    (hb : Same n (across i y z) (across r v w)) :
    Same n (force T i x y z) (force T r u v w) :=
  (ha.mul hx).add (hb.mul (middle hx hy hz))

lemma powers (hx : Close n x u) (hy : Close n y v) (hz : Close n z w)
    (ha : Same n (along T i x z) (along T r u w))
    (hb : Same n (across i y z) (across r v w)) :
    Same n (work T i x y z) (work T r u v w) :=
  ((ha.scale 2).mul hx.h).add (hb.mul (almost hx hy hz))

end ThreeBody.Space.Sides
