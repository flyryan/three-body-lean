module

public import ThreeBody.SpaceFlyoutWaveFast

/-! # Eagerly materialized launch powers, equivalent to the functional evaluator -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave.Numerical
open Sparse Enclosures
variable {p k x y t : ℝ} {m n : ℕ} {q : ℚ} {a b : Ball}
def direct (n : ℕ) (speed spin : Ball) : Cache :=
  let u := times n spin (point n (1/2))
  let f := sqrtBall n (minus (unit n) (times n u u))
  let is := invert n f
  let y := invert n (sqrtBall n (point n 5))
  let z := times n (times n is is) (point n (1/500))
  let w := times n (times n spin f) (point n (3/4))
  let v := times n speed is
  let iv := invert n v
  ⟨power n (times n (minus f u) y),power n (times n (plus f u) y),
    fun j => match j with
      | .ofNat i => power n v i
      | .negSucc i => power n iv (i+1),
    power n w,power n z,is⟩

def memo (u : Cache) : Cache :=
  let I := Array.range 32
  let l := I.map u.low
  let h := I.map u.high
  let v := I.map (fun i => u.speed (.ofNat i))
  let w := I.map (fun i => u.speed (.negSucc i))
  let a := I.map u.angular
  let z := I.map u.distance
  ⟨fun j => if h : j < l.size then l[j] else u.low j,
    fun j => if hj : j < h.size then h[j] else u.high j,
    fun j => match j with
      | .ofNat i => if hi : i < v.size then v[i] else u.speed j
      | .negSucc i => if hi : i < w.size then w[i] else u.speed j,
    fun j => if h : j < a.size then a[j] else u.angular j,
    fun j => if h : j < z.size then z[j] else u.distance j,u.scale⟩

theorem direct_eq (n : ℕ) (speed spin : Ball) : direct n speed spin = make n speed spin := by
  have ht (b : Ball) : table n b = power n b := funext (table_eq _ _)
  simp only [direct,make,signedTable,ht,Cache.mk.injEq]
  refine ⟨trivial,trivial,?_,trivial,trivial,trivial⟩
  funext i; cases i <;> rfl

theorem memo_eq (u : Cache) : memo u = u := by
  cases u
  simp only [memo,Cache.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,trivial⟩
  · funext j; split
    · rw [Array.getElem_map,Array.getElem_range]
    · rfl
  · funext j; split
    · rw [Array.getElem_map,Array.getElem_range]
    · rfl
  · funext j; cases j <;> simp only <;> split
    all_goals first | rfl | rw [Array.getElem_map,Array.getElem_range]
  · funext j; split
    · rw [Array.getElem_map,Array.getElem_range]
    · rfl
  · funext j; split
    · rw [Array.getElem_map,Array.getElem_range]
    · rfl

end Tidal.Shooting.Wave.Numerical

end ThreeBody.Space
