module

public import Tilt.Physical
public import Tilt.Classify

/-! Passing between real scalar functions and the ordered differential field. -/
@[expose] public section
noncomputable section
namespace Tilt.Clock
open Filter Set Topology
open scoped Matrix

def Reads (C : Clock) (f : ℝ → ℝ) (x : C.FieldAt) : Prop := C.raw f = ↑x

variable {C : Clock} {f g : ℝ → ℝ} {x y : C.FieldAt}

theorem reads_real (C : Clock) (z : ℝ) :
    C.Reads (fun _ => z) (algebraMap ℝ C.FieldAt z) := rfl

theorem reads_zero (C : Clock) : C.Reads (fun _ => 0) 0 := rfl

namespace Reads

theorem add (a : C.Reads f x) (b : C.Reads g y) : C.Reads (fun t => f t+g t) (x+y) :=
  show C.raw f + C.raw g = x.val+y.val by rw [a,b]

theorem sub (a : C.Reads f x) (b : C.Reads g y) : C.Reads (fun t => f t-g t) (x-y) :=
  show C.raw f - C.raw g = x.val-y.val by rw [a,b]

theorem mul (a : C.Reads f x) (b : C.Reads g y) : C.Reads (fun t => f t*g t) (x*y) :=
  show C.raw f * C.raw g = x.val*y.val by rw [a,b]

theorem div (a : C.Reads f x) (b : C.Reads g y) : C.Reads (fun t => f t/g t) (x/y) :=
  show C.raw f / C.raw g = x.val/y.val by rw [a,b]

theorem inv (a : C.Reads f x) : C.Reads (fun t => (f t)⁻¹) x⁻¹ :=
  show (C.raw f)⁻¹ = (x.val)⁻¹ by rw [a]

theorem neg (a : C.Reads f x) : C.Reads (fun t => -(f t)) (-x) :=
  show -(C.raw f) = -x.val by rw [a]

theorem pow (a : C.Reads f x) (k : ℕ) : C.Reads (fun t => (f t)^k) (x^k) := by
  induction k with
  | zero => simp only [pow_zero]; rfl
  | succ k ih => simp only [pow_succ]; exact ih.mul a

theorem eq (a : C.Reads f x) (b : C.Reads g y) : x=y ↔ f =ᶠ[C.atU] g := by
  rw [← Subtype.val_inj,← show C.raw f = x.val from a,← show C.raw g = y.val from b]
  exact C.raw_eq

theorem eq_at (a : C.Reads f x) (b : C.Reads g y) (e : x = y)
    (cf : ContinuousAt f C.instant) (cg : ContinuousAt g C.instant) :
    f C.instant = g C.instant :=
  tendsto_nhds_unique_of_eventuallyEq (cf.tendsto.mono_left C.near)
    (cg.tendsto.mono_left C.near) ((a.eq b).mp e)

theorem nonneg (a : C.Reads f x) (p : ∀ᶠ t in C.atU, 0 ≤ f t) : 0 ≤ x := by
  change (0 : C.Base) ≤ x.val
  rw [← show C.raw f = x.val from a]
  exact (Germ.coe_le (l:=C.atU) (f:=fun _ => (0:ℝ)) (g:=f)).mpr p

end Reads
end Tilt.Clock
