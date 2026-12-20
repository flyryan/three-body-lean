module

public import Skiff.Energy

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
lemma lamp_eq (z : ℝ→V ℝ) (c : ℝ) :
    (fun s=>s^3*(unit z s^3-lead c)) =ᶠ[atTop]
      (fun s=>radius z (s^3)*√(radius z (s^3))-s^3*lead c) := by
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t h
  rw [unit_eq,step,mul_sub,mul_div_cancel₀ _ (by positivity)]

def load (z w : ℝ→V ℝ) (c s : ℝ) := (9/2)*(s^3*(α z w s-√(2*c)))

lemma lamp (p : Duo c z w g f) :
    ∀ᶠ s in atTop, HasDerivAt (fun v=>v^3*(unit z v^3-lead c))
      (load z w c s/s) s := by
  have k : ∀ᶠ s in atTop,HasDerivAt (fun t=>radius z (t^3)*√(radius z (t^3))-t^3*lead c)
      (load z w c s/s) s := by
    filter_upwards [timewarp p.height_rate,eventually_gt_atTop (0:ℝ)] with s d h
    convert d.fun_sub (((hasDerivAt_id' s).fun_pow 3).mul_const (lead c)) using 1
    rw [load,alpha_eq,lead,smul_eq_mul]
    push_cast
    norm_num
    field_simp
    ring
  filter_upwards [k,eventually_gt_atTop (0:ℝ)] with s y b
  refine y.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds b] with t h
  change 0<t at h
  rw [unit_eq,step,mul_sub,mul_div_cancel₀ _ (by positivity)]

lemma next_unit (p : Duo c z w g f) (e : Compass c z w Z A)
    (u : Track n₀ (unit z)) (d : Grid n₀ (speed z w))
    (r : Grid n₀ (axis z)) (a : Grid n₀ (pull f)) :
    Track (n₀+1) (unit z) := by
  have h : Track n₀ (load z w c) := (track_const _ _).mul (enhanced p e u d r a)
  exact (h.advance (lamp p)).cube (scale p e) (pos p.mass)

end Skiff
