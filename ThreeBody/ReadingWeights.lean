module

public import ThreeBody.ReadingErrors
public import ThreeBody.SevenCube

/-! # Integer checks for the fourteen recorded encounter readings -/
@[expose] public section
namespace ThreeBody.Recovery.Stored

abbrev Row := List ℤ
abbrev Rows := List Row

/-- Columns of the two coefficient matrices, followed by error estimates.
The common coefficient denominator is 2^224. -/
structure Data where
  linear : Rows
  quad : Rows
  e₁ : Row
  e₂ : Row
  tail : Row

/-- The twelve rows include zero weights for both omitted readings.
The proposed norm bound and matrix have denominator 2^128. -/
structure Inverse where
  norm : ℤ
  rows : Rows

def scale : ℤ := 2^224
def divisor : ℤ := 2^128

def entry {α : Type} (l : List α) (i : ℕ) (z : α) : α := l[i]?.getD z

def dot : Row → Row → ℤ
  | a::s, b::t => a*b + dot s t
  | _,_ => 0

def mass : Row → ℤ
  | [] => 0
  | a::s => |a| + mass s

def total (f : ℕ → Row → ℤ) : ℕ → Rows → ℤ
  | _, [] => 0
  | i, a::s => f i a + total f (i+1) s

def residual (d : Data) (i : ℕ) (b : Row) : ℤ :=
  total (fun j a => |(if i=j then divisor*scale else 0) - dot b a|) 0 d.linear

def quadratic (d : Data) (b : Row) : ℤ := total (fun _ a => |dot b a|) 0 d.quad

/-- Four times the squared radius denominator clears all fractions,
including the factor 27/4 in the estimate for the analytic remainder. -/
def budget (d : Data) (i : ℕ) (b : Row) (D : ℤ) : ℤ :=
  4*D^2*(residual d i b + dot (b.map abs) d.e₁) +
  8*D*(quadratic d b + dot (b.map abs) d.e₂) + 27*dot (b.map abs) d.tail

def within (d : Data) (i : ℕ) (b : Row) (D L M : ℤ) : Prop :=
  L * budget d i b D ≤ 4*D^2*scale*(L*divisor-M)

instance (d : Data) (i : ℕ) (b : Row) (D L M : ℤ) : Decidable (within d i b D L M) := by
  unfold within
  infer_instance

def checkRow (d : Data) (u v : ℕ) (M D L : ℤ) (i : ℕ) (b : Row) : Bool :=
  decide (b.length=14 ∧ entry b u 0=0 ∧ entry b v 0=0 ∧ mass b ≤ M ∧ within d i b D L M)

def everyRow (f : ℕ → Row → Bool) : ℕ → Rows → Bool
  | _, [] => true
  | i, a::s => f i a && everyRow f (i+1) s

def test (d : Data) (u v : ℕ) (D L : ℤ) (w : Inverse) : Bool :=
  decide (w.rows.length=12 ∧ 0<w.norm) &&
  everyRow (checkRow d u v w.norm D L) 0 w.rows

/-- The two integers name the omitted readings, numbered from zero. -/
def both (d : Data) (u v : ℕ) (w : Inverse) : Bool :=
  test d u v (2^25) 71000 w && test d u v (2^24) 200000 w

theorem test_size {d : Data} {u v : ℕ} {D L : ℤ} {w : Inverse}
    (h : test d u v D L w = true) : w.rows.length=12 ∧ 0<w.norm :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

end ThreeBody.Recovery.Stored
