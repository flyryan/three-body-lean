module

public import Dune.Trunk

@[expose] public section
noncomputable section
namespace Dune
open Set Filter Topology Four Tilt Harbor Ferry Brine
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {r y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
variable {n₀ n₁ : ℕ} {l r₀ r₁ : ℝ→ℝ}
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {D P Q R E : V ℝ} {l₁ l₂ : ℝ}
variable {k h₀ : ι} {e g₀ : Stern.Edge}
open Skiff Horizon Jetty
variable {ξ η : V ps} {α β γ : ps}
variable [Fintype ι]
omit [Fintype ι] in
lemma coord_flow (p:∀ᶠ s in atTop,HasDerivAt x (y s) s) (Z:V ℝ) :
    Jetty.Flow (coord x Z) (fun s=>s^3*coord y Z s):=by
  filter_upwards [timewarp p,eventually_gt_atTop (0:ℝ)] with s h g
  have a:=pairing (hasDerivAt_const s Z) h
  simp only [zero_dotProduct,zero_add,dotProduct_smul,smul_eq_mul] at a
  change HasDerivAt (coord x Z) ((3*s^2)*coord y Z s) s at a
  convert a using 1
  field_simp

omit [Fintype ι] in
lemma pos_flow (p:∀ᶠ s in atTop,HasDerivAt x (y s) s) (Z:V ℝ) :
    Jetty.Flow (fun s=>coord x Z s/s^3) (fun s=>coord y Z s-coord x Z s/s^3) := by
  refine ((coord_flow p Z).div Jetty.Flow.cubic
    ((eventually_gt_atTop (0:ℝ)).mono fun s t=>(pow_pos t 3).ne')).congr ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s e
  field_simp

omit [Fintype ι] in
lemma vel_flow (p:∀ᶠ s in atTop,HasDerivAt y (z s) s) (Z:V ℝ) :
    Jetty.Flow (coord y Z) (fun s=>s^6*coord z Z s/s^3):=by
  refine (coord_flow p Z).congr ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s e
  field_simp

omit [Fintype ι] in
lemma column_drive (p:Arc q x y z) (Z W N:V ℝ) : Quay.Drive (column x y z Z W N) :=
  ⟨pos_flow (p.law.mono fun _ e=>e.1) Z,pos_flow (p.law.mono fun _ e=>e.1) W,
    pos_flow (p.law.mono fun _ e=>e.1) N,vel_flow (p.law.mono fun _ e=>e.2) Z,
    vel_flow (p.law.mono fun _ e=>e.2) W,vel_flow (p.law.mono fun _ e=>e.2) N⟩

end Dune
