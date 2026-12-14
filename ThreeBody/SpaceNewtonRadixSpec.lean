module

public import ThreeBody.SpaceNewtonRadixCapped

/-! # Signed packed polynomials with verified coefficient sums and two derivatives. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Radix
open Ribbon Finset
variable {p n m a b i j l w k : ℕ} {f g : ℕ → ℕ}

structure Spec where
  bits : ℕ
  slots : ℕ
  level : ℕ
  cap : ℕ

def Spec.mask (B : Spec) := B.cap * ones B.bits B.slots
def Spec.trim (B : Spec) : Spec :=
  ⟨B.bits, B.slots-1, B.level, B.slots*B.cap⟩

structure Spec.Safe (B : Spec) : Prop where
  pos : 0 < B.bits
  size : 0 < B.slots
  room : B.slots ≤ 2^B.level
  sum : B.slots*B.cap+1 < 2^B.bits

def Spec.test (B : Spec) : Bool :=
  0 < B.bits && 0 < B.slots && B.slots ≤ (1:ℕ) <<< B.level &&
    B.slots*B.cap+1 < (1:ℕ) <<< B.bits

lemma Spec.safe_of_test {B₀ : Spec} (h : B₀.test = true) : B₀.Safe := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,Nat.shiftLeft_eq,one_mul] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

structure Word where
  pos : ℕ
  neg : ℕ

namespace Word
def fits (B : Spec) (v : Word) : Bool :=
  ((v.pos &&& B.mask) == v.pos) && ((v.neg &&& B.mask) == v.neg)
def code (B : Spec) (v : Word) : Code :=
  (unsigned B.bits B.slots v.pos).minus (unsigned B.bits B.slots v.neg)
def start (B : Spec) (v : Word) : ℤ := (head B.bits v.pos:ℤ) - head B.bits v.neg
def finish (B : Spec) (v : Word) : ℤ := (total B.bits v.pos:ℤ) - total B.bits v.neg
def low (B : Spec) (v : Word) : ℤ := 2 * (head B.bits v.pos:ℤ) - (v.code B).mass
def slope (B : Spec) (v : Word) : Word :=
  ⟨diff B.bits B.level v.pos,diff B.bits B.level v.neg⟩
noncomputable def eval (B : Spec) (v : Word) (t : ℝ) : ℝ :=
  value B.bits B.slots v.pos t - value B.bits B.slots v.neg t

structure Valid (B : Spec) (v : Word) : Prop where
  left : Capped B.bits B.slots B.cap v.pos
  right : Capped B.bits B.slots B.cap v.neg

variable {B₀ : Spec} {W : Word}

lemma valid_of_fits (hB : B₀.Safe) (hf : W.fits B₀ = true) : W.Valid B₀ := by
  have hh : B₀.cap < 2^B₀.bits := by
    have := hB.sum
    have := Nat.le_mul_of_pos_left B₀.cap hB.size
    omega
  simp only [fits,Bool.and_eq_true,beq_iff_eq] at hf
  exact ⟨masked hB.pos hh hf.1,masked hB.pos hh hf.2⟩

variable (hv : W.Valid B₀) (hB : B₀.Safe)
include hv hB
lemma Valid.says (t : ℝ) : Code.Says B₀.bits 1 0 t (W.code B₀) (W.eval B₀ t) :=
  (hv.left.says hB.pos hB.sum t).minus (hv.right.says hB.pos hB.sum t)

lemma Valid.next : (W.slope B₀).Valid B₀.trim :=
  ⟨hv.left.next hB.room hB.sum,hv.right.next hB.room hB.sum⟩

lemma Valid.derivative (t : ℝ) :
    HasDerivAt (W.eval B₀) ((W.slope B₀).eval B₀.trim t) t :=
  (hv.left.derivative hB.room hB.sum t).sub (hv.right.derivative hB.room hB.sum t)

omit hv in
lemma first_eq : W.eval B₀ 0 = W.start B₀ := by
  simp only [eval,start,first hB.size,Int.cast_sub,Int.cast_natCast]

lemma Valid.last_eq : W.eval B₀ 1 = W.finish B₀ := by
  simp only [eval,finish,hv.left.last hB.pos hB.sum,hv.right.last hB.pos hB.sum,
    Int.cast_sub,Int.cast_natCast]

lemma Valid.bound (ht : |t| ≤ 1) : |W.eval B₀ t| ≤ (W.code B₀).mass := by
  change |_ - _| ≤ ((total B₀.bits W.pos + 1 * total B₀.bits W.neg : ℕ) : ℝ)
  rw [one_mul,Nat.cast_add]
  exact (abs_sub _ _).trans (add_le_add (hv.left.bound hB.pos hB.sum ht)
    (hv.right.bound hB.pos hB.sum ht))

lemma Valid.lower (ht : |t| ≤ 1) : (W.low B₀:ℝ) ≤ W.eval B₀ t := by
  have ha := (abs_le.mp (hv.left.move hB.pos hB.sum hB.size ht)).1
  have hb := le_trans (le_abs_self _) (hv.right.bound hB.pos hB.sum ht)
  change ((2 * (head B₀.bits W.pos:ℤ) -
    (↑(total B₀.bits W.pos + 1 * total B₀.bits W.neg):ℤ) : ℤ):ℝ) ≤ _ - _
  push_cast
  linarith
end Word

end Radix

end Newton

end ThreeBody.Space
