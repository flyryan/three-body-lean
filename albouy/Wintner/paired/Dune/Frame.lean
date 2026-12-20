module

public import Dune.Shade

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
variable {X₁ X₂ X₃:Quay.Path}
def roof (Z W N:V ℝ) (X₁ X₂:Quay.Path) (s:ℝ) :=
  shade Z W N (Quay.zx X₁ X₂ s) (Quay.zy X₁ X₂ s)

lemma over (T:Row ι ℝ) (m:ι→ℝ) (a:∀ i,0<m i) (h:perpendicular N T) (o j:ι) :
    N ⬝ᵥ (mean m u j T-mean m u o T)=0 := by
  have b (j:ι) : N ⬝ᵥ T j=N ⬝ᵥ T o:=by rw [← sub_eq_zero,←dotProduct_sub,h]
  rw [dotProduct_sub,mean_dot a j u b,mean_dot a o u b,sub_self]

lemma below (p:Study m I q v u) (o j:ι) (s:ℝ)
    (h:perpendicular (roof Z W N X₁ X₂ s) (q (s^3))) :
    Quay.zx X₁ X₂ s*(trunk m u o j q v Z W N).P s+
      Quay.zy X₁ X₂ s*(trunk m u o j q v Z W N).Q s=(trunk m u o j q v Z W N).R s := by
  have d:perpendicular (roof Z W N X₁ X₂ s) (acc m q (s^3)):=by
    intro i k
    rw [acc,dotProduct_sub,on_force _ _ h,on_force _ _ h,sub_zero]
  have y:=shade_iff.mp (over (u:=u) _ m p.run.mass d o j)
  simp only [trunk,column,coord,group]
  linear_combination s^6*y

omit [Fintype ι] in
lemma high (x y z:ℝ→V ℝ) (Z W N:V ℝ) {a b:ℝ} (h:0<t)
    (e:a*(column x y z Z W N).x t+b*(column x y z Z W N).y t=(column x y z Z W N).z t) :
    shade Z W N a b ⬝ᵥ x (t^3)=0:=by
  rw [shade_iff]
  simp only [column,coord] at e
  field_simp at e
  linarith

theorem shelter (p:Study m I q v u)
    (x:X₁=trunk m u o j q v Z W N) (y:X₂=trunk m u o k q v Z W N)
    (d:Quay.Frame X₁ X₂) :
    ∀ᶠ s in atTop, perpendicular (roof Z W N X₁ X₂ s) (q (s^3)) := by
  have h:=d.apply X₁.z X₂.z
  filter_upwards [clock.eventually p.plane,d.valid,h.1,h.2,eventually_gt_atTop (0:ℝ)] with t a b f r c
  subst X₁ X₂
  exact shade_of (independent _ _ _ _ _ _ _ _ _ b) a
    (fun _ l=>over _ _ p.run.mass l o j) (fun _ l=>over _ _ p.run.mass l o k)
    (high _ _ _ _ _ _ c f) (high _ _ _ _ _ _ c r)

end Dune
