module

public import ThreeBody.SpatialDyadic

/-! # Propagation of absolute errors through the four scalar operations -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Enclosures
open ThreeBody.Release Arithmetic

def point (n : ℕ) (q : ℚ) : Ball := ⟨⌊q*(den n:ℚ)⌋,1⟩

def plus (a b : Ball) : Ball := ⟨a.mid+b.mid,a.rad+b.rad⟩

def minus (a b : Ball) : Ball := ⟨a.mid-b.mid,a.rad+b.rad⟩

/-- Keep the full product scale until the last operation. -/
def product (a b : Ball) : Ball :=
  ⟨a.mid*b.mid, a.rad*b.rad + |a.mid| * b.rad + a.rad * |b.mid|⟩

def shorten (m : ℕ) (a : Ball) : Ball := ⟨a.mid / den m, a.rad / den m + 2⟩

def times (n : ℕ) (a b : Ball) : Ball := shorten n (product a b)

def fixed (n : ℕ) : Ops Ball := ⟨point n,plus,minus,times n⟩

variable {n m : ℕ} {a b : Ball} {x y : ℝ}

lemma point_ok (n : ℕ) (q : ℚ) : Holds n (point n q) q := by
  let z := ⌊q*(den n:ℚ)⌋
  have hl : (z:ℝ) ≤ (q:ℝ) * den n := by exact_mod_cast Int.floor_le (q*(den n:ℚ))
  have hu : (q:ℝ) * den n < (z:ℝ) + 1 := by exact_mod_cast Int.lt_floor_add_one (q*(den n:ℚ))
  have l := mul_le_mul_of_nonneg_right hl (gap_pos n).le
  have u := mul_lt_mul_of_pos_right hu (gap_pos n)
  rw [mul_assoc,den_gap,mul_one] at l
  rw [mul_assoc,den_gap,mul_one,add_mul,one_mul] at u
  change |(q:ℝ) - read n z| ≤ read n 1
  rw [read_one,read,abs_of_nonneg (sub_nonneg.mpr l)]
  linarith

lemma Holds.add (ha : Holds n a x) (hb : Holds n b y) : Holds n (plus a b) (x+y) := by
  unfold Holds plus
  simp only [read_add,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

lemma Holds.sub (ha : Holds n a x) (hb : Holds n b y) : Holds n (minus a b) (x-y) := by
  unfold Holds minus
  simp only [read_sub,read_add]
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add ha hb)

lemma Holds.product (ha : Holds n a x) (hb : Holds m b y) :
    Holds (n+m) (Enclosures.product a b) (x*y) := by
  unfold Holds Enclosures.product
  simp only [read_add,read_mul,read_abs]
  have eq : x*y - read n a.mid*read m b.mid =
      (x-read n a.mid)*(y-read m b.mid) + read n a.mid*(y-read m b.mid) +
        (x-read n a.mid)*read m b.mid := by ring
  rw [eq]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) ha.nonneg
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)

lemma read_short (m n : ℕ) (a : Ball) :
    read n (shorten m a).rad = read n (a.rad / den m) + 2*gap n := by
  rw [shorten,read_add]
  simp [read]

lemma Holds.shorten (ha : Holds (n+m) a x) : Holds n (Enclosures.shorten m a) x := by
  unfold Holds at *
  rw [read_short]
  have h := read_div m n a.mid
  have k := read_div m n a.rad
  simp only [Enclosures.shorten]
  rw [abs_le] at *
  constructor <;> linarith [gap_pos n,h.1,h.2,k.2,ha.1,ha.2]

theorem fixed_models (n : ℕ) : Models (fixed n) (Holds n) where
  literal := point_ok n
  add := Holds.add
  sub := Holds.sub
  mul ha hb := (ha.product hb).shorten

end ThreeBody.Space.Enclosures
