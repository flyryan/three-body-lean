module

public import Skiff.Scale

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
variable (p : Duo c z w g f) (e : Compass c z w Z A)

lemma vector_eq (z w : ℝ→V ℝ) {s:ℝ} (a : 0<radius z (s^3)) (h : 0<s) :
    pace w s = (unit z s)⁻¹ • speed z w s := by
  unfold pace unit speed drift
  rw [smul_smul]
  congr 1
  have := Real.sqrt_pos.mpr a
  field_simp

include p e in
lemma pace_grid (u : Track n₀ (unit z)) (d : Grid n₀ (speed z w)) :
    Grid n₀ (pace w) := by
  refine (d.smul (u.inverse (scale p e) (pos p.mass).ne')).congr ?_
  filter_upwards [clock.eventually p.pos,eventually_gt_atTop 0] with t k l
  exact (vector_eq z w k l).symm

include p in
lemma work_deriv :
    ∀ᶠ s in atTop,HasDerivAt (fun t=>energy w (radius z) c (t^3))
      (6*(pace w s ⬝ᵥ pull f s)/s^5/s) s := by
  filter_upwards [timewarp p.work,eventually_gt_atTop 0] with s k l
  convert k using 1
  simp only [pace,pull,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  field_simp
  ring

include p e in
lemma keep_work (u : Track n₀ (unit z)) (d : Grid n₀ (speed z w))
    (a : Grid n₀ (pull f)) : Track n₀ (work z w c) := by
  have k : Tendsto (energy w (radius z) c) atTop (𝓝 0) := by
    refine (e.balance.div_atTop tendsto_id).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t l
    simp only [id_eq,mul_div_cancel_left₀ _ l.ne']
  unfold work
  simpa only [sub_zero] using
    ((track_const _ 6).mul ((pace_grid p e u d).dot a)).gain (k:=5) (by decide)
      (work_deriv p) (k.comp clock)

end Skiff
