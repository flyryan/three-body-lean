module

public import ThreeBody.SpaceFlyoutWaveDyads

/-! # Sharing powers in the real launch polynomial -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave.Numerical
open Sparse Enclosures
variable {p k x y t : ℝ} {m n : ℕ} {q : ℚ} {a b : Ball}
def power (n : ℕ) (a : Ball) : ℕ → Ball
  | 0 => unit n
  | i+1 => times n (power n a i) a

/-- Common exponents are materialized together. All larger exponents
fall back to the same rule on demand. -/
def table (n : ℕ) (a : Ball) : ℕ → Ball :=
  let A := (Array.range 32).map (power n a)
  fun j => if h : j < A.size then A[j] else power n a j

def signedTable (n : ℕ) (a : Ball) : ℤ → Ball :=
  let f := table n a
  let g := table n (invert n a)
  fun
    | .ofNat j => f j
    | .negSucc j => g (j+1)

lemma power_ok (ha : Holds n a x) (m : ℕ) :
    Holds n (power n a m) (x^m) := by
  induction m with
  | zero => rw [power,pow_zero];exact unit_ok _
  | succ m ih => rw [power,pow_succ];exact product_ok ih ha

lemma table_eq (n : ℕ) (a : Ball) (j : ℕ) : table n a j = power n a j := by
  unfold table
  split
  · rw [Array.getElem_map,Array.getElem_range]
  · rfl

lemma table_ok (ha : Holds n a x) (m : ℕ) :
    Holds n (table n a m) (x^m) := by rw [table_eq];exact power_ok ha _

lemma signed_ok (ha : Holds n a x) (hb : Enclosures.gap n ≤ x) (j : ℤ) :
    Holds n (signedTable n a j) (x^j) := by
  cases j with
  | ofNat i => simpa [signedTable] using table_ok ha i
  | negSucc i =>
    rw [zpow_negSucc,←inv_pow]
    exact table_ok (invert_ok ha hb) (i+1)

structure Cache where
  low : ℕ → Ball
  high : ℕ → Ball
  speed : ℤ → Ball
  angular : ℕ → Ball
  distance : ℕ → Ball
  scale : Ball

def make (n : ℕ) (speed spin : Ball) : Cache :=
  let u := times n spin (point n (1/2))
  let f := sqrtBall n (minus (unit n) (times n u u))
  let is := invert n f
  let y := invert n (sqrtBall n (point n 5))
  let z := times n (times n is is) (point n (1/500))
  let w := times n (times n spin f) (point n (3/4))
  ⟨table n (times n (minus f u) y),table n (times n (plus f u) y),
    signedTable n (times n speed is),table n w,table n z,is⟩

structure Models (a : Cache) (n : ℕ) (p k : ℝ) : Prop where
  low : ∀ i, Holds n (a.low i) (left k ^ i)
  high : ∀ i, Holds n (a.high i) (right k ^ i)
  speed : ∀ i, Holds n (a.speed i) ((p/frequency k) ^ i)
  angular : ∀ i, Holds n (a.angular i) ((3*k*frequency k/4) ^ i)
  distance : ∀ i, Holds n (a.distance i) ((1/(500*frequency k^2)) ^ i)
  scale : Holds n a.scale (frequency k)⁻¹

end Tidal.Shooting.Wave.Numerical

end ThreeBody.Space
