module

public import Beam.Grid

@[expose] public section
noncomputable section
namespace Beam
open Set Filter Topology Polynomial

open Four Tilt Horizon
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
variable {X Y Z : ι → ℝ} {a c o i : ι} {L : Grid ι}

lemma relation (L : Grid ι) (X Y Z : ι → ℝ) (i : ι) :
    L.err X i * area L.o L.a L.c Y Z - L.err Y i * area L.o L.a L.c X Z +
    L.err Z i * area L.o L.a L.c X Y =
    tri (cut (pick L.o L.a L.c i) X) (cut (pick L.o L.a L.c i) Y)
      (cut (pick L.o L.a L.c i) Z) := by
  rw [determinant]
  simp only [Grid.err,area]
  ring

lemma reduced_area (X Y : ι → ℝ) (o a c : ι) (t : ℝ) :
    area o a c (t⁻¹ • X) Y=t⁻¹*area o a c X Y := by
  simp only [area,Pi.smul_apply,smul_eq_mul]
  ring

variable {W : Row ι ℝ}

lemma transfer (f : leanOn W) (L : Grid ι) (x y z : V ℝ) (i : ι) {t : ℝ} (e : 0<t) :
    L.err (angle W x) i * area L.o L.a L.c (angle W y) (angle W z) =
    (t*L.err (angle W y) i) * area L.o L.a L.c (t⁻¹ • angle W x) (angle W z) -
    (t*L.err (angle W z) i) * area L.o L.a L.c (t⁻¹ • angle W x) (angle W y) := by
  have h := relation L (angle W x) (angle W y) (angle W z) i
  rw [←slice,←slice,←slice,(f.slice _).vanish] at h
  rw [reduced_area,reduced_area]
  field_simp
  linear_combination h

lemma area_limit {q v : ℝ → Row ι ℝ} {y z : V ℝ} {Y Z : ι → ℝ}
    {a f : ℝ → ℝ} {c o r : ι} (u : ∀ i,Tendsto
      (fun t=>angle (q t) y i - a t) atTop (𝓝 (Y i)))
    (w : ∀ i,Tendsto (fun t=>angle (v t) z i - f t) atTop (𝓝 (Z i))) :
    Tendsto (fun t=>area o r c (angle (q t) y) (angle (v t) z)) atTop
      (𝓝 (area o r c Y Z)) := by
  simpa only [area,sub_sub_sub_cancel_right] using
    (((u r).sub (u o)).mul ((w c).sub (w o))).sub (((u c).sub (u o)).mul ((w r).sub (w o)))

end Beam
