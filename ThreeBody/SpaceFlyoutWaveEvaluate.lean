module

public import ThreeBody.SpaceFlyoutWaveTables

/-! # Reading the real correction by outward-rounded integer intervals -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave.Numerical
open Sparse Enclosures
variable {p k x y t : ℝ} {m n : ℕ} {q : ℚ} {a b : Ball}
namespace Cache
variable {u : Cache}

def termValue (u : Cache) (n : ℕ) (a : Term) : Ball :=
  if a.mode.i then zero else
  let base := times n (u.low (a.mode.a+a.mode.c)) (u.high (a.mode.b+a.mode.d))
  let v := times n (times n base (u.speed a.mode.e)) (u.angular a.mode.k)
  times n (point n a.coeff) v

def rowValue (u : Cache) (n : ℕ) (r : Row) : Ball :=
  r.data.foldr (fun t v => plus (u.termValue n t) v) zero

def bandValue (u : Cache) (n : ℕ) (a : Band) : Ball :=
  times n (u.distance a.order) (u.rowValue n a.row)

def evaluate (u : Cache) (n : ℕ) (P : Series) :=
  let v := P.data.foldr (fun t k => plus (u.bandValue n t) k) zero
  times n u.scale v

lemma term_ok (h : Models u n p k) (a : Term) :
    Holds n (u.termValue n a) (readTerm p k a) := by
  rw [termValue,readTerm]
  split
  · exact zero_ok n
  exact product_ok (point_ok _ _) (product_ok
    (product_ok (product_ok (h.low _) (h.high _)) (h.speed _)) (h.angular _))

lemma row_ok (h : Models u n p k) (r : Row) :
    Holds n (u.rowValue n r) (r.val (realState p k)).re := by
  rw [rowValue,readRow_eq]
  induction r.data with
  | nil => exact zero_ok n
  | cons t ts ih =>
    rw [List.foldr_cons,List.map_cons,List.sum_cons]
    exact (term_ok h t).add ih

lemma band_ok (h : Models u n p k) (a : Band) :
    Holds n (u.bandValue n a) (a.val (realState p k)).re := by
  rw [bandValue,readBand_eq]
  apply product_ok (h.distance _)
  rw [←readRow_eq]
  exact row_ok h _

lemma evaluate_ok (h : Models u n p k) (P : Series) :
    Holds n (u.evaluate n P) ((frequency k)⁻¹*(P.val (realState p k)).re) := by
  apply product_ok h.scale
  rw [Series.val]
  induction P.data with
  | nil => exact zero_ok n
  | cons t ts ih =>
    rw [List.foldr_cons,Series.cons,Complex.add_re]
    exact (band_ok h t).add ih

end Cache

end Tidal.Shooting.Wave.Numerical

end ThreeBody.Space
