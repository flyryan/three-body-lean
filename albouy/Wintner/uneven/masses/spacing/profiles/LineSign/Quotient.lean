module

public import LineSign.Scheme

@[expose] public section
namespace LineSign

namespace Scheme
open Form

/-- Homogenizations of polynomial identities are valid after balancing degrees. -/
lemma division (f g b : Form) (s : ∀ x y, val x y f * val x y b = val x y g)
    {x y z : ℤ} (e : z≠0) (nb : get x y z b ≠ 0) :
    raise z (get x y z g) (f.deg+b.deg-g.deg) /
      raise z (get x y z b) (g.deg-(f.deg+b.deg)) = get x y z f := by
  have hc : raise z (get x y z b) (g.deg-(f.deg+b.deg)) ≠ 0 := by
    unfold raise
    split
    · exact nb
    · exact mul_ne_zero nb (pow_ne_zero _ e)
  have h : raise z (get x y z g) (f.deg+b.deg-g.deg) =
      get x y z f * raise z (get x y z b) (g.deg-(f.deg+b.deg)) := by
    apply Int.cast_injective (α:=ℝ)
    have eq (i j : ℕ) : i+(j-i)=max i j := by omega
    rw [Int.cast_mul,cast_raise,cast_raise,value_get _ _ _ g e,value_get _ _ _ f e,
      value_get _ _ _ b e,←s,mul_assoc _ ((z:ℝ)^_),←pow_add,eq]
    rw [←mul_assoc (_*(z:ℝ)^_),mul_mul_mul_comm _ ((z:ℝ)^f.deg),
      mul_assoc _ ((z:ℝ)^f.deg * _),←pow_add,←pow_add,eq,max_comm]
  rw [h,Int.mul_ediv_cancel _ hc]

def byRatio (f : Form) (g b : Scheme)
    (s : ∀ x y, val x y f * val x y b.form = val x y g.form) : Scheme where
  form := f
  read := fun x y z => raise z (g.read x y z) (f.deg+b.form.deg-g.form.deg) /
      raise z (b.read x y z) (g.form.deg-(f.deg+b.form.deg))
  guard := fun x y z => g.guard x y z && b.guard x y z && decide (b.read x y z ≠ 0)
  correct := by
    intro x y z e h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    rw [g.correct x y z e h.1.1,b.correct x y z e h.1.2]
    exact division f g.form b.form s e ((b.correct x y z e h.1.2) ▸ h.2)

end Scheme

end LineSign
