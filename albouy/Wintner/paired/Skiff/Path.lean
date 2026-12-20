module

public import Skiff.Wedge

@[expose] public section
noncomputable section
namespace Skiff
open Set Filter Topology Four Tilt Harbor Ferry Brine
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {r y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
variable {n₀ n₁ : ℕ} {l r₀ r₁ : ℝ→ℝ}
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
lemma arm_eq (w : ℝ→V ℝ) {s:ℝ} (a : 0<radius z (s^3)) (h : 0<s) :
    arm z w s=unit z s • unit_turn z w (s^3) := by
  rw [arm,related w a (pow_pos h 3),smul_smul,unit,half]
  congr 1
  field_simp

variable (p : Duo c z w g f) (e : Compass c z w Z A)
include p in
lemma ray_deriv (i : Idx) :
    ∀ᶠ s in atTop, HasDerivAt (fun t=>axis z t i)
      ((3/unit z s^4)*(arm z w s ⨯₃ axis z s) i/s^3/s) s := by
  filter_upwards [timewarp (heading p),clock.eventually p.pos,eventually_gt_atTop 0]
    with s h a b
  convert hasDerivAt_pi.mp h i using 1
  · rfl
  rw [arm_eq w a b,twist,←unit_eq]
  simp only [axis,map_smul,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul]
  have k : 0<unit z s := by unfold unit;positivity
  field_simp

include p e in
lemma next_axis (u : Track n₀ (unit z)) (r : Grid n₀ (axis z)) (j : Grid n₀ (arm z w)) :
    Grid (n₀+3) (axis z) := by
  intro i
  have k:=tendsto_pi_nhds.mp (e.bearing.comp clock) i
  exact (((track_const n₀ 3).div (u.pow 4) ((scale p e).pow 4) (pow_ne_zero 4 (pos p.mass).ne')).mul
    ((j.cross r) i)).damped (ray_deriv p i) k (by decide)

end Skiff
