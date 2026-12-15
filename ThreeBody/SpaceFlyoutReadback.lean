module

public import ThreeBody.SpaceFlyoutSnapshot
public import ThreeBody.SpaceReadSeed

/-! # One finite series table for all coordinates at a chosen precision -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau Arithmetic
namespace Enclosures
namespace Detect

open Reading (Sampler Consistent scalar Computes readPoint Usable)
variable {b : Sampler} {d : Enclosures.Input} {q : ℚ}

/-- A single evaluation of the vector makes all twenty-six coordinates
available at this precision. There is no upper bound on that precision. -/
@[noinline] def pin (b : Sampler) (n : ℕ) (v : Horizon.Shared.Point) : Sampler :=
  fun m => if m = n then v else b m

lemma pin_eq (b : Sampler) (n : ℕ) (v : Horizon.Shared.Point) (he : v = b n) :
    pin b n v = b := by
  funext m
  simp only [pin]
  split
  next h => rw [h,he]
  rfl

def rawRow (b : Sampler) (h : Consistent b) := Arithmetic.input (scalar b h)

lemma rawRow_ok {A : Sphere} (h : Consistent b) (ha : Computes b A) :
    RelRow Value (rawRow b h) A := by
  apply Tracks.input_spec
  intro i
  exact Reading.scalar_ok h ha i

/-- Pass the evaluated vector as an explicit argument before building
any scalar closures. The equality proof is erased from the program. -/
@[noinline] def materialize (b : Sampler) (h : Consistent b) (n : ℕ)
    (v : Horizon.Shared.Point) (he : v = b n) : Row Number :=
  rawRow (pin b n v) (by rw [pin_eq b n v he];exact h)

@[noinline] def single (b : Sampler) (h : Consistent b) (n : ℕ) : Row Number :=
  materialize b h n (b n) rfl

lemma single_eq (b : Sampler) (h : Consistent b) (n : ℕ) :
    single b h n = rawRow b h := by
  unfold single materialize
  simp only [pin_eq b n _ rfl]

/-- The time series is evaluated at a rational disk argument. Its physical
time does not need to be specified, inverted, or even known in advance. -/
def rowAt (c : Circuit.Plan) (d : Enclosures.Input) (h : Usable d) (q : ℚ)
    (hq : |q| < 1) (n : ℕ) :=
  single (readPoint c d (h.ready c) q hq) (h.consistent c hq) n

theorem rowAt_ok {M : Masses} {e : ℝ} {I : Sphere} {v : ℝ → Sphere}
    (hd : Describes d M e (width M e) I) (hv : DiskData v (coeffs M e I))
    (c : Circuit.Plan) (h : Usable d) (hq : |q| < 1) (n : ℕ) :
    RelRow Value (rowAt c d h q hq n) (v q) := by
  rw [rowAt,single_eq]
  exact rawRow_ok _ (Reading.computes hd hv _ hq)

end Detect
end Enclosures

end ThreeBody.Space
