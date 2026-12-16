module

public import ThreeBody.SpatialSideAdvance

/-! # Why the missing signed entry does not matter when the shape stays equilateral -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Sides

variable {x y z u v w : Row} {p q : Shape} {d l : Trace}
  {T i j k r : ℝ} {m n : ℕ}

lemma Close.self (x : Row) : Close 0 x x :=
  ⟨Same.zero rfl,Same.zero rfl,Same.zero rfl⟩

theorem Dynamics.regular (P : Dynamics T i j k p) (n : ℕ) :
    Rows n p p ∧ Same n p.d p.d :=
  aligned P P ⟨.self _,.self _,.self _⟩ rfl n

lemma zero_cross (i : ℝ) (h : Same n y.s z.s) (py : 0 < y.s 0) :
    Same n (across i y z) (fun _ => 0) := by
  have hh := h.gravity py
  apply ((hh.sub hh.right.same).scale i).congr EventuallyEq.rfl
  filter_upwards with t
  ring

lemma only_main (T i : ℝ) (h : Same n x.s z.s) (px : 0 < x.s 0) :
    Same n (along T i x z) (fun t => (-T)*factor x.s t) := by
  have hh := h.gravity px
  apply ((hh.left.same.scale (-T)).add (zero_cross i h px)).congr EventuallyEq.rfl
  filter_upwards with t
  ring

lemma no_twist {a : Trace} (h : Same n a (fun _ => 0)) (hd : Regular n d) :
    Same n (fun t => a t*d t) (fun _ => 0) := by
  apply (h.mul hd.same).congr EventuallyEq.rfl
  filter_upwards with t
  ring

/-- No common opposite mass or signed motion is required here. -/
lemma equal_step (H : Law T i d x y z) (K : Law T r l u v w)
    (py : 0 < y.s 0) (pv : 0 < v.s 0)
    (hx : Close n x u) (hy : Close n y v) (hz : Close n z w)
    (hxy : Same n x.s y.s) (hyz : Same n y.s z.s)
    (hd : Regular n d) (hl : Regular n l) : Close (n+1) x u := by
  have ha := only_main T i (hxy.trans hyz) H.pos
  have hb := only_main T r (hx.s.symm.trans ((hxy.trans hyz).trans hz.s)) K.pos
  have h₁ := zero_cross i hyz py
  have h₂ := zero_cross r (hy.s.symm.trans (hyz.trans hz.s)) pv
  exact advance H K hx hy hz
    (ha.trans (((hx.s.gravity H.pos).scale (-T)).trans hb.symm))
    (h₁.trans h₂.symm) ((no_twist h₁ hd).trans (no_twist h₂ hl).symm)

end ThreeBody.Space.Sides
