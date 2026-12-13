module

public import ThreeBody.SpaceLocalClear
public import ThreeBody.SpaceReadPrime

/-! # Queries on both sides of an exact binary from ordinary data -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Local
open Arithmetic
variable {M : Masses} {e t s x y z : ℝ} {k n m r j : ℕ}

open ThreeBody.Release
open Enclosures hiding Point
variable {d : Input} {p : Params Cell} {i : Row Cell} {f : ℝ → Phase}
  {c : Circuit.Plan} {vs : List Choice} {ys : Path} {v : Answer}
  {X : Sphere} {T : ℝ} {ε y₂ y₃ : ℚ} {u : Target}

open Horizon.Shared (compact outputBits compact_error)
variable {sys : Enclosures.System} {X₀ V₀ : Trio} {h₀ : Ordinary X₀} {t₀ : Number}
  {D : Set ℝ} {F : ℝ → Triple3} {res : Search.Positions}

open Reading
variable {a : Example} {q r₀ : ℚ} {h : Genuine a} {hq : Offset q}
  {b : Cartesian} {ho : Ordinary b.x} {j₀ : ℕ} {Y : Search.Positions}

def shiftTime (b : Cartesian) (r : ℚ) : Number := b.time.plus (known r)

lemma relative_time (hb : Matches b M e f t) (r : ℚ) :
    t + (shiftTime b r).val = (r:ℝ) := by
  simp [shiftTime,hb.2.2.2]

theorem shifted (hb : Matches b sys.physical e f t) (H : Run sys.physical e f)
    (hall : lifetime sys.physical e f = univ)
    (hv : evolve c k sys b.x b.v ho vs = some ys)
    (he : 0 < ε) (hy : physical k sys b.x b.v ho ys (shiftTime b r₀) ε n = some res) :
    ‖orbit sys.physical e f r₀ - Search.realize res‖ < (ε:ℝ) := by
  have h₁ := (physical_ok (hb.maximal H hall) hv he hy).2
  rw [relative_time hb] at h₁
  exact h₁

theorem half_before (hb : Matches b sys.physical e f t) (H : Run sys.physical e f)
    (hall : lifetime sys.physical e f = univ)
    (hv : evolve c k sys b.x b.v ho vs = some ys)
    (he : 0 < ε) (hy : physical k sys b.x b.v ho ys b.time.half ε n = some res) :
    ‖orbit sys.physical e f (t / 2) - Search.realize res‖ < (ε:ℝ) := by
  have h₁ := (physical_ok (hb.maximal H hall) hv he hy).2
  have ht : t + b.time.half.val = t / 2 := by
    rw [Number.val_half,hb.2.2.2]
    ring
  rwa [ht] at h₁

/-- The sign of the offset is the sign of the actual physical start time. -/
lemma signed_time (H : Run M e f) (hq : Offset q) :
    let t := stamp (diskPath M e f q)
    (q < 0 → t < 0) ∧ (0 < q → 0 < t) := by
  have hz : stamp (diskPath M e f 0) = 0 := by
    rw [diskPath,expanded_zero,H.globe_zero]
    simp [stamp,pack]
  have hq' := abs_lt.mp (interior hq.lt)
  have h₀ : (0:ℝ) ∈ Ioo (-1:ℝ) 1 := by constructor <;> norm_num
  constructor
  · intro h
    exact (H.series.clock hq' h₀ (by exact_mod_cast h)).trans_eq hz
  intro h
  exact hz.symm.trans_lt (H.series.clock h₀ hq' (by exact_mod_cast h))

theorem exact_hit (hb : Matches b sys.physical e f t) (H : Run sys.physical e f)
    (hall : lifetime sys.physical e f = univ)
    (hv : evolve c k sys b.x b.v ho vs = some ys)
    (he : 0 < ε) (hy : physical k sys b.x b.v ho ys (shiftTime b 0) ε n = some res) :
    ‖pos sys.physical (f 0) - Search.realize res‖ < (ε:ℝ) := by
  have he' := shifted hb H hall hv he hy
  rwa [Rat.cast_zero,H.starts.1] at he'

end Local

end ThreeBody.Space
