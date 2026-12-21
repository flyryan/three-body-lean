module

public import LineSign.Surface

@[expose] public section
namespace LineSign

namespace Form

def span : Form → ℕ
  | .left => 1
  | .right | .atom _ => 0
  | .add f g => max (span f) (span g)
  | .mul f g => span f + span g
  | .neg f => span f
  | .pow f n => span f * n

lemma slim (f : Form) : Fit f.mass f.span f := by
  induction f with
  | left => simpa only [Fit,mass,span,left_val] using Cap.left
  | right => simpa only [Fit,mass,span,right_val] using Cap.right
  | atom z => simpa only [Fit,mass,span,atom_val] using Cap.atom z
  | neg f ih => simp only [Fit,mass,span,val];exact Cap.neg ih
  | add f g hi hj => exact hi.add hj
  | mul f g hi hj => exact hi.mul hj
  | pow f k hi => exact hi.pow k

def fits (n : ℕ) (f : Form) : Bool := decide (f.mass≤n ∧ f.span≤1)

lemma coveredBy {n : ℕ} {f : Form} (h : f.fits n=true) : Fit n 1 f :=
  Cap.lift f.slim (of_decide_eq_true h).1 (of_decide_eq_true h).2

end Form

structure Window where
  a : Form
  b : Form
  den : Form
  cost : ℕ

namespace Window
open Form

def gate (d h : ℕ) (w : Window) (f : Scheme) : Bool :=
  w.a.fits w.cost && w.b.fits w.cost && w.den.fits w.cost &&
    Scheme.surface d h w.cost w.a w.b w.den f

def Contains (w : Window) (u v : ℝ) : Prop :=
  ∃ x y, 0<x ∧ 0<y ∧ 0<val x y w.den ∧ u=val x y w.a / val x y w.den ∧
    v=val x y w.b / val x y w.den

theorem sign {d h : ℕ} {w : Window} {f : Scheme} (s : gate d h w f=true)
    {u v : ℝ} (q : Contains w u v) : 0<val u v f.form := by
  obtain ⟨x,y,hx,hy,e,rfl,rfl⟩:=q
  simp only [gate,Bool.and_eq_true] at s
  exact Scheme.pass (coveredBy s.1.1.1) (coveredBy s.1.1.2)
    (coveredBy s.1.2) s.2 hx hy e

end Window

end LineSign
