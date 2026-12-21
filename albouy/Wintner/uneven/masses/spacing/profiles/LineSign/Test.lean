module

public import LineSign.Fast

@[expose] public section
namespace LineSign

namespace Form

variable {x y : ℝ} {n d h : ℕ} {u v r f : Form}

def test (d h n : ℕ) (u v r f : Form) : Bool :=
  let a := seed d
  let b := a^(f.deg+1)
  let c := integer a b r
  decide (f.mass*n^f.deg < 2^d) && decide (0<c) &&
    valid d h (get (integer a b u) (integer a b v) c f)

theorem region (p : Fit n 1 u) (q : Fit n 1 v) (s : Fit n 1 r)
    (proof : test d h n u v r f = true) (hx : 0<x) (hy : 0<y) (he : 0<val x y r) :
    0<val (val x y u/val x y r) (val x y v/val x y r) f := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at proof
  have e := proof.1.2
  have fit:=covered p q s f
  have k : 0<val x y (hom u v r f).top := by
    refine Cap.certify fit proof.1.1 proof.2 ?_ hx hy
    have h : 0 < val (seed d) ((seed d:ℝ)^(f.deg+1)) r := by
      have z := (show (0:ℝ) < (integer (seed d) ((seed d)^(f.deg+1)) r:ℝ) from
        by exact_mod_cast e)
      rw [integer_cast,Int.cast_pow] at z
      exact z
    rw [value_get _ _ _ f e.ne',integer_cast,integer_cast,integer_cast,Int.cast_pow,
      hom_valid (u:=u) (v:=v) h.ne' f,degree]
  rw [hom_valid (u:=u) (v:=v) he.ne' f] at k
  exact pos_of_mul_pos_left k (by positivity)

end Form

end LineSign
