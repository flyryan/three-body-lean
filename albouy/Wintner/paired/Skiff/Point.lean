module

public import Skiff.Secant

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
def point (q : ℝ→Row ι ℝ) (s : ℝ) := (s^3)⁻¹ • q (s^3)
def gap (q : ℝ→Row ι ℝ) (i j : ι) (s : ℝ) := point q s j-point q s i
def Points (n : ℕ) (q : ℝ→Row ι ℝ) := ∀ i,Grid n (fun s=>point q s i)

lemma Points.gap (a : Points n₀ q) (i j : ι) : Grid n₀ (Skiff.gap q i j) :=
  (a j).sub (a i)

variable [Fintype ι]

lemma site (p : Exterior m I q v u) (i : ι) :
    Tendsto (fun t=>point q t i) atTop (𝓝 (u i)) :=
  (tendsto_pi_nhds.mp p.limit i).comp clock

lemma leg_limit (p : Exterior m I q v u) (i j : ι) :
    Tendsto (gap q i j) atTop (𝓝 (u j-u i)) :=
  (site p j).sub (site p i)

lemma Points.leg_grid (a : Points n₀ q) (p : Exterior m I q v u)
    (e : u j≠u i) (d : ℝ) :
    Grid n₀ (fun t=>leg d (Skiff.gap q i j t)) := by
  have l:=leg_limit p i j
  have u:=a.gap i j
  have j:=sub_ne_zero.mpr e
  exact u.smul ((track_const _ d).mul (((u.distance l j).inverse (len_limit l)
    (len_pos j).ne').pow 3))

lemma difference (p : Exterior m I q v u) (i j : ι) (e : i≠j)
    (b : Step (Harbor.edge q i j) (Harbor.edge v i j) n₀) :
    Grid n₀ (fun s=>s • gap q i j s) := by
  refine (b.direction.smul (b.size.pow 2)).congr ?_
  filter_upwards [eventually_gt_atTop (0:ℝ),clock.eventually p.late] with s a h
  have c : 0<radius (Harbor.edge q i j) (s^3) := by
    apply len_pos
    exact sub_ne_zero.mpr (p.run.apart _ h j i (Ne.symm e))
  rw [gap,point,Pi.smul_apply,Pi.smul_apply,←smul_sub,
    show q (s^3) j-q (s^3) i=Harbor.edge q i j (s^3) from rfl,display_z _ c a,smul_smul,
    smul_smul]
  congr 1
  field_simp

end Skiff
