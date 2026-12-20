module

public import Skiff.Group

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
variable [Fintype ι] (p : Exterior m I q v u)
include p

lemma position_rule (i : ι) (k : Idx) :
    ∀ᶠ s in atTop,HasDerivAt (fun t=>t^3*(home m u q i t k-u i k)) (3*gain m u v i s k/s) s := by
  have b : ∀ᶠ t in atTop,HasDerivAt (fun t=>mean m u i (q t)) (mean m u i (v t)) t :=
    p.late.mono fun _ h=>derivative_mean (p.run.first _ h) m u i
  filter_upwards [timewarp b,eventually_gt_atTop 0] with s h l
  have y:= (hasDerivAt_pi.mp h k).fun_sub (((hasDerivAt_id' s).fun_pow 3).mul_const (u i k))
  refine HasDerivAt.congr_of_eventuallyEq (f:=fun t=>mean m u i (q (t^3)) k-t^3*u i k)
    ?_ ?_
  · convert y using 1
    simp only [gain,flow,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
    norm_num
    field_simp
  filter_upwards [lt_mem_nhds l] with t ht
  change 0<t at ht
  simp only [home,Pi.smul_apply,smul_eq_mul]
  field_simp

lemma gain_track (a : Points n₀ q) (i : ι) : Grid n₀ (gain m u v i) := by
  intro k
  exact ((track_const _ 3).mul (reaction p a i k)).gain (k:=3) (by decide)
    (ride p i k) (tendsto_pi_nhds.mp (flow_limit p i) k)

lemma home_track (a : Points n₀ q) (i : ι) : Grid (n₀+1) (home m u q i) :=
  fun k=>((track_const _ 3).mul (gain_track p a i k)).advance (position_rule p i k)

lemma home_read (a : ∀ n,Points n q) (i : ι) :
    Tops (home m u q i) (fun k=>pc (u i k) + pc (3*(-force m u i k))*px) :=
  fun k=>All.resonant (fun n=>(track_const n 3).mul (gain_track p (a n) i k))
    ((tendsto_pi_nhds.mp (gain_limit p i) k).const_mul 3) (position_rule p i k)

lemma flow_read (a : ∀ n,Points n q) (i : ι) :
    Tops (flow m u v i) (fun k=>pc (u i k)) :=
  fun k=>All.damped (fun n=>(track_const n 3).mul (reaction p (a n) i k))
    (ride p i k) (tendsto_pi_nhds.mp (flow_limit p i) k) (by decide)

end Skiff
