module

public import ThreeBody.SpaceFlyoutWaveProjection

/-! # Sharing repeated launch powers after exact phase reduction -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave.Numerical
open Sparse Enclosures
variable {p k x y t : ℝ} {m n : ℕ} {q : ℚ} {a b : Ball}
def compressRow (r : Row) : Row := Row.collect ⟨r.data.map term⟩
def compressBand (a : Band) : Band := ⟨a.order,compressRow a.row⟩
def compress (P : Series) : Series := ⟨P.data.map compressBand⟩

lemma row_eq (p k : ℝ) (r : Row) :
    ((compressRow r).val (realState p k)).re = (r.val (origin p k)).re := by
  rw [compressRow,Row.collect_val,Row.val,Row.val]
  dsimp only
  induction r.data with
  | nil => rfl
  | cons t ts ih => rw [List.map_cons,Row.total_cons,Row.total_cons,
      Complex.add_re,Complex.add_re,rotate_eq,ih]

lemma band_eq (p k : ℝ) (a : Band) :
    ((compressBand a).val (realState p k)).re = (a.val (origin p k)).re := by
  rw [compressBand,Band.val,Band.val,←Complex.ofReal_pow,←Complex.ofReal_pow,
    Orbit.real_mul_re,Orbit.real_mul_re]
  dsimp only
  rw [row_eq]
  rfl

lemma compress_eq (p k : ℝ) (P : Series) :
    ((compress P).val (realState p k)).re = (P.val (origin p k)).re := by
  rw [compress,Series.val,Series.val]
  dsimp only
  induction P.data with
  | nil => rfl
  | cons a as ih => rw [List.map_cons,Series.cons,Series.cons,Complex.add_re,Complex.add_re,
      band_eq,ih]

lemma readRow_eq (p k : ℝ) (r : Row) :
    (r.val (realState p k)).re = (r.data.map (readTerm p k)).sum := by
  rw [Row.val]
  induction r.data with
  | nil => rfl
  | cons t ts ih => rw [Row.total_cons,Complex.add_re,ih,readTerm_eq,List.map_cons,List.sum_cons]

lemma readBand_eq (p k : ℝ) (a : Band) :
    (a.val (realState p k)).re =
      (1/(500*frequency k^2))^a.order * (a.row.data.map (readTerm p k)).sum := by
  rw [Band.val,←Complex.ofReal_pow,Orbit.real_mul_re,readRow_eq]
  rfl

end Tidal.Shooting.Wave.Numerical

end ThreeBody.Space
