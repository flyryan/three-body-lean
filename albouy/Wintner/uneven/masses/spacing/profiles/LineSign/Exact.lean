module

public import LineSign.Cancel

@[expose] public section
namespace LineSign

namespace Scheme
open Form

def cancels (d : ℕ) (f : Scheme) : Bool :=
  let a:=seed d
  let b:=a^(f.form.deg+1)
  decide (f.form.mass < 2^d) && f.guard a b 1 && (f.read a b 1 == 0)

lemma zero {d : ℕ} {f : Scheme} (h : cancels d f=true) (x y : ℝ) : val x y f.form=0 := by
  simp only [cancels,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  apply Cap.cancel f.form.simple h.1.1 _ x y
  have he := (f.correct _ _ _ one_ne_zero h.1.2).symm.trans h.2
  have e := integer_cast (seed d) (seed d^(f.form.deg+1)) f.form
  unfold integer at e
  rw [he,Int.cast_zero, Int.cast_pow] at e
  exact e.symm

def validate (d : ℕ) (r : Form) (n b : Scheme) :=
  cancels d (raw r * b - n)

theorem identified {d : ℕ} {r : Form} {g b : Scheme} (k : validate d r g b=true) :
    ∀ x y, val x y r * val x y b.form = val x y g.form := by
  intro x y
  have z:=zero (f:=raw r*b-g) k x y
  change val x y (r*b.form-g.form)=0 at z
  rw [sub_val,mul_val,sub_eq_zero] at z
  exact z

def exactForm (d : ℕ) (r : Form) (g b : Scheme) (k : validate d r g b=true) :=
  byRatio r g b (identified k)

lemma compressed {d : ℕ} {r : Form} {g b : Scheme} {k : validate d r g b=true} :
    (exactForm d r g b k).form = r := rfl

end Scheme

end LineSign
