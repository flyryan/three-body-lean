module

public import ThreeBody.SpatialSideHidden

/-! # Fifth order determines all side derivatives for the reduced Newtonian equations -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Sides

variable {x y z u v w : Row} {p q : Shape} {d l : Trace}
  {T i j k r : ℝ} {m n : ℕ}

lemma equal_pair (H : Law T i d x y z) (K : Law T j d y z x) (pz : 0 < z.s 0)
    (ha : Same 2 x.s y.s) (hb : Same 2 y.s z.s) (hc : Same 2 z.s x.s) : Close 0 x y := by
  have hs := (only_main T i hc.symm H.pos).trans
    (((ha.gravity H.pos).scale (-T)).trans (only_main T j ha.symm K.pos).symm)
  have ht := (zero_cross i hb K.pos).trans (zero_cross j hc pz).symm
  exact recover_row H K ha (forces ha hb hc hs ht).drop.drop

/-- Third order plus the first order at which the sides differ suffices.
This includes the ordinary, non-equilateral case at order three. -/
theorem varying (P : Dynamics T i j k p) (Q : Dynamics T i j k q)
    (h : Three (n+3) p q) (hne : ¬ EqualLengths n p) (r : ℕ) : Three r p q := by
  have hd : p.d 0 = q.d 0 := by
    by_contra hh
    exact hne (hidden P Q h hh)
  have hv : Rows 0 p q := recover P Q (h.lower (by omega))
  exact (aligned P Q hv hd r).1.sizes

theorem fifth (P : Dynamics T i j k p) (Q : Dynamics T i j k q)
    (h : Three 5 p q) (r : ℕ) : Three r p q := by
  by_cases hh : EqualLengths 2 p
  · have hab := equal_pair P.first P.second P.third.pos hh.ab hh.bc hh.ca
    have hbc := equal_pair P.second P.third P.first.pos hh.bc hh.ca hh.ab
    have hv : Rows 0 p q := recover P Q (h.lower (by decide))
    exact (round_compare P Q hv hab hbc r).sizes
  exact varying P Q h hh r

/-- A criterion for agreement through the fourth derivative but not the fifth. -/
theorem sharp (P : Dynamics T i j k p) (Q : Dynamics T i j k q)
    (h : Rows 0 p q) (he : EqualLengths 1 p) (hv : p.a.v 0 ≠ p.b.v 0)
    (hd : p.d 0 ≠ q.d 0) : Three 4 p q ∧ ¬ Three 5 p q := by
  have hh := rows_step P Q (rows_step P Q h (he.lower (Nat.zero_le _))) he
  refine ⟨extend P Q hh,?_⟩
  intro h₅
  have hm : EqualLengths 2 p := hidden P Q h₅ hd
  exact hv (equal_pair P.first P.second P.third.pos hm.ab hm.bc hm.ca).v.value

end ThreeBody.Space.Sides
