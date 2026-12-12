module

public import ThreeBody.Ejection

/-! # An exact check of bounded polynomial enclosures used for seven encounters -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
namespace Seven
/-- Tail coefficients in order of increasing power. The final multiplication
is omitted in a direct Horner implementation. -/
def evalTail (x : ℝ) : List ℤ → ℝ
  | [] => 0
  | c :: l => c + x * evalTail x l

def mass : List ℤ → ℤ
  | [] => 0
  | c :: l => |c| + mass l

/-- Numerator for evaluation at 1/2 with denominator 2^length. -/
def halfTail : List ℤ → ℤ
  | [] => 0
  | c :: l => c * 2^(l.length+1) + halfTail l

theorem tail_bound {x : ℝ} (h : |x| ≤ 1) (l : List ℤ) :
    |evalTail x l| ≤ (mass l : ℝ) := by
  induction l with
  | nil => simp [evalTail,mass]
  | cons c l ih =>
    rw [evalTail,mass,Int.cast_add,Int.cast_abs]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h).trans ih

theorem eval_half (l : List ℤ) :
    evalTail (1/2) l * 2^l.length = (halfTail l : ℝ) := by
  induction l with
  | nil => simp [evalTail,halfTail]
  | cons c l ih =>
    rw [evalTail,halfTail,List.length_cons,Int.cast_add,Int.cast_mul,Int.cast_pow,
      Int.cast_ofNat,pow_succ,←ih]
    ring

def base : ℤ := 2^96

lemma base_pos : 0 < (base : ℝ) := by unfold base; norm_num

/-- Integer endpoints represent closed intervals after division by 2^bits. -/
structure Box where
  bits : ℕ
  lo : ℤ
  hi : ℤ

def Box.contains (b : Box) (y : ℝ) := (b.lo:ℝ) ≤ y*2^b.bits ∧ y*2^b.bits ≤ (b.hi:ℝ)

/-- A row of a numerical table. The polynomial center, stated radius,
nominal six-decimal output, and the two separate run boxes are data.
This structure makes no assumption that any trajectory hits the box. -/
structure Output where
  head : ℤ
  tail : List ℤ
  radius : ℕ
  micro : ℤ
  run72 : Box
  run144 : Box

namespace Output

def center (o : Output) (x : ℝ) :=
  ((o.head:ℝ) + x * evalTail x o.tail) / (base:ℝ)

def width (o : Output) := (o.radius:ℝ)/(base:ℝ)
def encloses (o : Output) (x y : ℝ) := |y - o.center x| ≤ o.width

def pad (o : Output) := mass o.tail + (o.radius:ℤ)
def factor (o : Output) : ℤ := 2^o.tail.length


/-- Integer bounds use one extra factor 2 to avoid any division. -/
def scaled (o : Output) : ℤ := 2*o.head*o.factor + halfTail o.tail
def lower (o : Output) : ℤ := o.scaled - 2*(o.radius:ℤ)*o.factor
def upper (o : Output) : ℤ := o.scaled + 2*(o.radius:ℤ)*o.factor
def denom (o : Output) : ℤ := 2*base*o.factor

theorem centered (o : Output) (x : ℝ) : o.center x * base = (o.head:ℝ) + x*evalTail x o.tail :=
  div_mul_cancel₀ _ base_pos.ne'

theorem error_bound {o : Output} {x y : ℝ} (h : o.encloses x y) :
    |y*(base:ℝ) - ((o.head:ℝ) + x*evalTail x o.tail)| ≤ (o.radius:ℝ) := by
  rw [←o.centered x,←sub_mul,abs_mul,abs_of_pos base_pos]
  exact (le_div_iff₀ base_pos).mp h

theorem envelope {o : Output} {x y : ℝ} (hx : |x| ≤ 1) (h : o.encloses x y) :
    |y*(base:ℝ) - o.head| ≤ (o.pad:ℝ) := by
  have ht : |x*evalTail x o.tail| ≤ (mass o.tail:ℝ) := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans (tail_bound hx o.tail)
  have he := error_bound h
  rw [pad,Int.cast_add,Int.cast_natCast]
  exact (abs_sub_le _ ((o.head:ℝ) + x*evalTail x o.tail) _).trans
    (by rw [add_sub_cancel_left,add_comm (mass o.tail:ℝ)]; exact add_le_add he ht)

theorem nominal {o : Output} {y : ℝ} (h : o.encloses (1/2) y) :
    (o.lower:ℝ) ≤ y*o.denom ∧ y*o.denom ≤ (o.upper:ℝ) := by
  have hi := abs_le.mp (error_bound h)
  have ha := mul_le_mul_of_nonneg_right hi.1 (by positivity : 0 ≤ (2:ℝ)^o.tail.length)
  have hb := mul_le_mul_of_nonneg_right hi.2 (by positivity : 0 ≤ (2:ℝ)^o.tail.length)
  simp only [lower,upper,denom,scaled,factor]
  push_cast
  rw [←eval_half]
  constructor <;> linarith only [ha,hb]

end Output

end Seven

end ThreeBody
