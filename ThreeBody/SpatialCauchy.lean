module

public import ThreeBody.SpatialSpinCriterion

/-! # Supplying a real input one rational approximation at a time -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Enclosures
open ThreeBody.Release Arithmetic

/-- Input guarantee for a user-supplied approximation routine. -/
def Approximates (q : ℕ → ℚ) (x : ℝ) := ∀ n, |x - (q n:ℝ)| ≤ (Search.noise n:ℝ)

def fromRoutine (q : ℕ → ℚ) : Name := fun n =>
  ⟨(point n (q n)).mid,2⟩

theorem Approximates.rep {q : ℕ → ℚ} {x : ℝ} (h : Approximates q x) :
    Rep (fromRoutine q) x := by
  constructor
  · intro n
    have ht := point_ok n (q n)
    have he : (Search.noise n:ℝ) = gap n := by simp [gap,Search.noise]
    have hi : |(q n:ℝ) - read n (point n (q n)).mid| ≤ gap n := by
      simpa only [Holds,point,read_one] using ht
    have ha := (abs_sub_le x (q n:ℝ) (read n (point n (q n)).mid)).trans (add_le_add (h n) hi)
    rw [he,←two_mul] at ha
    change |x - read n (point n (q n)).mid| ≤ read n 2
    simpa only [read,Int.cast_ofNat] using ha
  · simpa only [fromRoutine,read,Int.cast_ofNat,mul_zero] using gap_zero.const_mul 2

def routine (q : ℕ → ℚ) (h : ∃ x, Approximates q x) : Number where
  data := fromRoutine q
  valid := by
    obtain ⟨x,hx⟩ := h
    exact ⟨x,hx.rep⟩

theorem routine_value {q : ℕ → ℚ} {x : ℝ} (h : Approximates q x) :
    (routine q ⟨x,h⟩).val = x :=
  Number.val_eq h.rep

/-- The two representations of input numbers convert both ways. -/
theorem number_approximations (p : Number) :
    Approximates (approx p.data p.readable) p.val :=
  p.rep.accurate p.readable

end ThreeBody.Space.Enclosures
