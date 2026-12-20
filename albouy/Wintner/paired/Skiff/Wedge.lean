module

public import Skiff.Work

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
lemma display_z (z : ℝ→V ℝ) {s:ℝ} (a : 0<radius z (s^3)) (h : 0<s) :
    z (s^3) = (s^2 * unit z s^2) • axis z s := by
  rw [unit_sq,mul_div_cancel₀ _ (by positivity),axis,direction,ray,smul_inv_smul₀ a.ne']

variable (p : Duo c z w g f) (e : Compass c z w Z A)
include p in
lemma angular_deriv (i : Idx) :
    ∀ᶠ s in atTop, HasDerivAt (fun u=>momentum z w (u^3) i)
      ((3*unit z s^2)*(axis z s ⨯₃ pull f s) i/s^2/s) s := by
  filter_upwards [timewarp (derivative_spin p),clock.eventually p.pos,eventually_gt_atTop 0]
    with s h a b
  convert hasDerivAt_pi.mp h i using 1
  rw [display_z z a b]
  simp only [pull,map_smul,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul]
  field_simp

include p e in
lemma keep_arm (u : Track n₀ (unit z)) (r : Grid n₀ (axis z))
    (a : Grid n₀ (pull f)) : Grid n₀ (arm z w) := by
  intro i
  have k:=tendsto_pi_nhds.mp (e.spin.comp clock) i
  have b:=((track_const _ 3).mul (u.pow 2)).mul ((r.cross a) i)
  have d:=b.gain (k:=2) (by decide) (angular_deriv p i) k
  simpa only [arm,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,sub_zero] using d

end Skiff
