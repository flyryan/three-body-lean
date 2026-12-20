module

public import Dune.Force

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
def coord (x:ℝ→V ℝ) (Z:V ℝ) (s:ℝ) := Z ⬝ᵥ x (s^3)
def column (x y z:ℝ→V ℝ) (Z W N:V ℝ) : Quay.Path :=
  ⟨fun s=>coord x Z s/s^3,fun s=>coord x W s/s^3,fun s=>coord x N s/s^3,
    coord y Z,coord y W,coord y N,
    fun s=>s^6*coord z Z s,fun s=>s^6*coord z W s,fun s=>s^6*coord z N s⟩

def trunk (m:ι→ℝ) (u:Row ι ℝ) (o j:ι) (q v:ℝ→Row ι ℝ) (Z W N:V ℝ) :=
  column (group m u o j q) (group m u o j v) (group m u o j (acc m q)) Z W N

lemma column_read (p:Study m I q v u) (o j:ι) (Z W N:V ℝ) :
    Quay.Column (trunk m u o j q v Z W N) (stamp m u o j Z W) := by
  have pos (Z:V ℝ) : Read (fun s=>coord (group m u o j q) Z s/s^3)
      (Jetty.line (Z ⬝ᵥ (u j-u o)) (Z ⬝ᵥ rise m u o j)) := by
    refine ((group_pos p o j).onto Z).congr ?_
    filter_upwards with s
    simp only [home,coord,group,dotProduct_smul,dotProduct_sub,smul_eq_mul];ring
  have vel (Z:V ℝ) : Read (coord (group m u o j v) Z) (pc (Z ⬝ᵥ (u j-u o))) :=
    project (group_vel p o j) Z
  have light (Z:V ℝ):Quay.Light (fun s=>s^6*coord (group m u o j (acc m q)) Z s):=by
    refine lighten (group_light p Z o j) ?_
    filter_upwards with s
    simp only [hit,coord,group,dotProduct_smul,dotProduct_sub,smul_eq_mul];ring
  obtain ⟨_,a,_⟩:=light Z
  exact ⟨pos Z,pos W,vel Z,vel W,a.all,light W⟩

end Dune
