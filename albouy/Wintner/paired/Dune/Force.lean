module

public import Dune.SumLight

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
open Quay

lemma cluster_light (p:Study m I q v u) (W:V ℝ) (o j:ι) (h:j∈cluster u o) :
    Light (fun s=>W ⬝ᵥ remote m u o (point q s) j) := by
  simp only [remote,dotProduct_sum]
  apply light_sum _ (fun i s=>W ⬝ᵥ toward m (point q s) j i)
  intro i f
  have z:u i - u j≠0:=by
    rw [inside.mp h];exact sub_ne_zero.mpr (fun e=>Finset.mem_compl.mp f (inside.mpr e))
  exact (gap_stroke p j i).light z W (m i)

lemma hit_light (p:Study m I q v u) (W:V ℝ) (o:ι) :
    Light (fun s=>W ⬝ᵥ hit m u q o s) := by
  have t : Light (fun s=>W ⬝ᵥ mean m u o (force m (point q s))) := by
    simp_rw [external m u o]
    simp only [mean,dotProduct_smul,dotProduct_sum,smul_eq_mul]
    apply light_const
    apply light_sum _ (fun j s=>m j*(W ⬝ᵥ remote m u o (point q s) j))
    intro i h;exact light_const _ (cluster_light p W o i h)
  refine lighten t ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s h
  rw [point,force_rescale q m (by positivity),mean_scale,←pow_mul];rfl

lemma group_light (p:Study m I q v u) (W:V ℝ) (o j:ι) :
    Light (fun s=>W ⬝ᵥ (hit m u q j s-hit m u q o s)) := by
  simp only [dotProduct_sub]
  exact light_sub (hit_light p W j) (hit_light p W o)

lemma group_pos (p:Study m I q v u) (o j:ι) :
    Stroke (fun s=>home m u q j s-home m u q o s) (u j-u o) (rise m u o j) := by
  have h (i:ι) : Stroke (home m u q i) (u i) ((-3:ℝ) • force m u i) := by
    apply stroke_compose
    simpa only [Pi.smul_apply,smul_eq_mul,neg_mul,mul_neg] using
      home_read p.toExterior (fun n=>(p.all n).points) i
  rw [rise,smul_sub];exact (h j).wedge (h o)

lemma group_vel (p:Study m I q v u) (o j:ι) :
    Tops (fun s=>Skiff.flow m u v j s-Skiff.flow m u v o s) (constV (u j-u o)) := by
  have h:=flow_read p.toExterior (fun n=>(p.all n).points)
  intro i
  simp only [Pi.sub_apply,constV,map_sub]
  exact (h j i).sub (h o i)

end Dune
