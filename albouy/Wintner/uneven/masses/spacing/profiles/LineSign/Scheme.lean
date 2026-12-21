module

public import LineSign.Test

@[expose] public section
namespace LineSign

/-- An alternative arithmetic circuit for a total-degree evaluation.
    Its Boolean guard records all the nonzero denominators actually used. -/
structure Scheme where
  form : Form
  read : ℤ → ℤ → ℤ → ℤ
  guard : ℤ → ℤ → ℤ → Bool
  correct : ∀ x y z, z ≠ 0 → guard x y z = true → read x y z = Form.get x y z form

namespace Scheme
open Form

def raw (f : Form) : Scheme where
  form := f
  read := fun x y z => get x y z f
  guard := fun _ _ _ => true
  correct := by intros; rfl

def mul (s t : Scheme) : Scheme where
  form := s.form*t.form
  read := fun x y z => s.read x y z*t.read x y z
  guard := fun x y z => s.guard x y z && t.guard x y z
  correct := by
    intro x y z e h
    obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp h
    rw [s.correct x y z e a,t.correct x y z e b]
    rfl

def add (s t : Scheme) : Scheme where
  form := s.form+t.form
  read := fun x y z =>
    raise z (s.read x y z) (t.form.deg-s.form.deg) +
    raise z (t.read x y z) (s.form.deg-t.form.deg)
  guard := fun x y z => s.guard x y z && t.guard x y z
  correct := by
    intro x y z e h
    obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp h
    rw [s.correct x y z e a,t.correct x y z e b]
    rfl

def neg (s : Scheme) : Scheme where
  form := -s.form
  read := fun x y z => -s.read x y z
  guard := s.guard
  correct := by
    intro x y z e h
    rw [s.correct x y z e h]
    rfl

def pow (s : Scheme) (n : ℕ) : Scheme where
  form := s.form^n
  read := fun x y z => s.read x y z ^ n
  guard := s.guard
  correct := by
    intro x y z e h
    rw [s.correct x y z e h]
    rfl

instance (n : ℕ) : OfNat Scheme n := ⟨raw (ofNat(n))⟩
instance : Add Scheme := ⟨add⟩
instance : Mul Scheme := ⟨mul⟩
instance : Neg Scheme := ⟨neg⟩
instance : Sub Scheme := ⟨fun f g=>f+ -g⟩
instance : Pow Scheme ℕ := ⟨pow⟩

end Scheme

end LineSign
