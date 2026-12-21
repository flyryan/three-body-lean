module

public import LineSign.Quotient

@[expose] public section
namespace LineSign

namespace Scheme
open Form

def surface (d h n : ℕ) (u v r : Form) (f : Scheme) : Bool :=
  let a:=seed d
  let b:=a^(f.form.deg+1)
  let c:=integer a b r
  let x:=integer a b u
  let y:=integer a b v
  decide (f.form.mass*n^f.form.deg < 2^d) && decide (0<c) &&
    f.guard x y c && valid d h (f.read x y c)

theorem pass {x y : ℝ} {n d h : ℕ} {u v r : Form} {f : Scheme}
    (p : Fit n 1 u) (q : Fit n 1 v) (s : Fit n 1 r)
    (proof : surface d h n u v r f = true) (hx : 0<x) (hy : 0<y) (he : 0<val x y r) :
    0<val (val x y u/val x y r) (val x y v/val x y r) f.form := by
  apply region (d:=d) (h:=h) p q s _ hx hy he
  simp only [surface,Bool.and_eq_true,decide_eq_true_eq] at proof
  simp only [test,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨proof.1.1,(f.correct _ _ _ proof.1.1.2.ne' proof.1.2) ▸ proof.2⟩

end Scheme

end LineSign
