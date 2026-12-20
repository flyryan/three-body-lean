module

public import Skiff.Forces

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
variable [Fintype ι]
def home (m : ι→ℝ) (u : Row ι ℝ) (q : ℝ→Row ι ℝ) (i : ι) (s : ℝ) :=
  (s^3)⁻¹ • mean m u i (q (s^3))
def flow (m : ι→ℝ) (u : Row ι ℝ) (v : ℝ→Row ι ℝ) (i : ι) (s : ℝ) :=
  mean m u i (v (s^3))
def hit (m : ι→ℝ) (u : Row ι ℝ) (q : ℝ→Row ι ℝ) (i : ι) (s : ℝ) :=
  s^6 • mean m u i (acc m q (s^3))
def gain (m : ι→ℝ) (u : Row ι ℝ) (v : ℝ→Row ι ℝ) (i : ι) (s : ℝ) :=
  s^3 • (flow m u v i s - u i)

variable (p : Exterior m I q v u)
include p

lemma hit_limit (i : ι) :
    Tendsto (hit m u q i) atTop (𝓝 (force m u i)) := by
  unfold hit
  simpa only [Function.comp_def,←pow_mul,mean_force p.run.mass] using (p.rate i).comp clock

lemma flow_limit (i : ι) :
    Tendsto (flow m u v i) atTop (𝓝 (u i)) := (p.cloud i).comp clock

lemma ride (i : ι) (k : Idx) :
    ∀ᶠ s in atTop,HasDerivAt (fun t=>flow m u v i t k) (3*hit m u q i s k/s^3/s) s := by
  have b : ∀ᶠ t in atTop, HasDerivAt (fun t=>mean m u i (v t)) (mean m u i (acc m q t)) t :=
    p.late.mono fun _ h=>derivative_mean (p.run.second _ h) m u i
  filter_upwards [timewarp b,eventually_gt_atTop 0] with s h l
  convert hasDerivAt_pi.mp h k using 1
  · rfl
  simp only [hit,Pi.smul_apply,smul_eq_mul]
  field_simp

lemma gain_limit (i : ι) : Tendsto (gain m u v i) atTop (𝓝 (-force m u i)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  have h:= (tendsto_pi_nhds.mp (hit_limit p i) j).const_mul 3
  have d:=(track_zero h).val (ride p i j) (tendsto_pi_nhds.mp (flow_limit p i) j) (by decide) h
  rw [show -(3*force m u i j)/(↑(3:ℕ):ℝ) = -force m u i j by push_cast;ring] at d
  exact d

end Skiff
