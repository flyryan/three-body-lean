module

public import Skiff.Run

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
lemma Grid.secant (a : Grid n₀ x) (b : Grid n₀ y)
    (l : Tendsto x atTop (𝓝 X)) (k : Tendsto y atTop (𝓝 X)) (h : X≠0)
    (d : Grid n₀ (fun s=>s • (x s-y s))) :
    Track n₀ (fun s=>s*(len (x s)-len (y s))) := by
  refine ((d.dot (a.add b)).div ((a.distance l h).add (b.distance k h))
    ((len_limit l).add (len_limit k)) (add_pos (len_pos h) (len_pos h)).ne').congr ?_
  filter_upwards [l.eventually_ne h,k.eventually_ne h] with t e f
  rw [div_eq_iff (add_pos (len_pos e) (len_pos f)).ne',smul_dotProduct,smul_eq_mul,
    dotProduct_add,sub_dotProduct,sub_dotProduct,dotProduct_comm (y t) (x t),
    ←len_sq,←len_sq]
  ring

lemma inverse_change (a : Track n₀ r₀) (b : Track n₀ r₁)
    (l : Tendsto r₀ atTop (𝓝 c)) (k : Tendsto r₁ atTop (𝓝 c)) (h : c≠0)
    (d : Track n₀ (fun s=>s*(r₀ s-r₁ s))) :
    Track n₀ (fun s=>s*((r₀ s)⁻¹^3-(r₁ s)⁻¹^3)) := by
  have j:=((a.pow 2).add (a.mul b)).add (b.pow 2)
  have w:= ((a.mul b).inverse (l.mul k) (mul_ne_zero h h)).pow 3
  refine ((((track_const _ (-1)).mul d).mul j).mul w).congr ?_
  filter_upwards [l.eventually_ne h,k.eventually_ne h] with t e f
  field_simp
  ring

def leg (a : ℝ) (D : V ℝ) := (a*(len D)⁻¹^3) • D

lemma Grid.gradient (a : Grid n₀ x) (b : Grid n₀ y)
    (l : Tendsto x atTop (𝓝 X)) (k : Tendsto y atTop (𝓝 X)) (h : X≠0)
    (d : Grid n₀ (fun s=>s • (x s-y s))) (c : ℝ) :
    Grid n₀ (fun s=>s • (leg c (x s)-leg c (y s))) := by
  have v:=a.distance l h
  have r:=inverse_change v (b.distance k h) (len_limit l) (len_limit k)
    (len_pos h).ne' (a.secant b l k h d)
  have u:=(v.inverse (len_limit l) (len_pos h).ne').pow 3
  refine (((d.smul u).add (b.smul r)).smul (track_const n₀ c)).congr ?_
  exact Eventually.of_forall fun s=>by
    ext i
    simp only [leg,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
    ring

end Skiff
