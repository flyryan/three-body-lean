module

public import Dune.Frame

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
lemma Quad.resolve (g:Quad u o i j k) (mass:∀ i,0<m i) (T:Row ι ℝ)
    (r:N ⬝ᵥ (T i-T o)=0) (a:N ⬝ᵥ (mean m u j T-mean m u o T)=0)
    (b:N ⬝ᵥ (mean m u k T-mean m u o T)=0) : ∀ l,N ⬝ᵥ (T l-T o)=0 := by
  have w:N ⬝ᵥ mean m u o T=N ⬝ᵥ T o := by
    have h := sub_eq_zero.mp (by rw [←dotProduct_sub];exact r : N ⬝ᵥ T i-N ⬝ᵥ T o=0)
    rw [g.two_mean,dotProduct_smul,dotProduct_add,dotProduct_smul,
      dotProduct_smul,h,←add_smul,inv_smul_smul₀ (add_pos (mass _) (mass _)).ne']
  rw [g.unique_mean (mass _),dotProduct_sub,w,←dotProduct_sub] at a
  rw [g.swap.unique_mean (mass _),dotProduct_sub,w,←dotProduct_sub] at b
  intro l
  rcases g.all l with e|e|e|e
  · rw [e,sub_self,dotProduct_zero]
  · rw [e];exact r
  · rw [e];exact a
  · rw [e];exact b

theorem lifting (g:Quad u o i j k) (p:Study m I q v u)
    (l:View Z W N) (x:X₁=trunk m u o j q v Z W N) (y:X₂=trunk m u o k q v Z W N)
    (z:X₃=inner m u o i q v Z W N) (d:Quay.Frame X₁ X₂) :
    ∀ᶠ s in atTop,¬(Quay.zx X₁ X₂ s*X₁.u s+Quay.zy X₁ X₂ s*X₁.v s=X₁.w s ∧
      Quay.zx X₁ X₂ s*X₂.u s+Quay.zy X₁ X₂ s*X₂.v s=X₂.w s ∧
      Quay.zx X₁ X₂ s*X₃.u s+Quay.zy X₁ X₂ s*X₃.v s=X₃.w s) := by
  filter_upwards [shelter p x y d,clock.eventually p.late,eventually_gt_atTop (0:ℝ)] with s a f h e
  apply p.rotates
  refine p.run.plane f (shade_ne l (Quay.zx X₁ X₂ s) (Quay.zy X₁ X₂ s)) (fun i=>a i o)
    (g.resolve p.run.mass (v (s^3)) ?_ ?_ ?_)
  · apply shade_iff.mpr
    have q:=e.2.2
    rw [z] at q
    simp only [inner,twig,rate,coord,Harbor.edge] at q
    apply mul_left_cancel₀ h.ne'
    linear_combination q
  · apply shade_iff.mpr
    have b:=e.1;rw [x] at b ⊢;exact b
  · apply shade_iff.mpr
    have c:=e.2.1;rw [y] at c ⊢;exact c

end Dune
