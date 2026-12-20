module

public import Tern.Matching

@[expose] public section
noncomputable section
namespace Tern
open Set Filter Topology Four Tilt Harbor Ferry Brine
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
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
open Dune
local notation "cc" => (PowerSeries.constantCoeff (R:=ℝ))
local notation "dc" => (PowerSeries.coeff (R:=ℝ) 1)
variable {r μ s : ℝ}
variable {f₀ : ℝ→V ℝ} {σ τ κ χ : ps}
local notation "hh" => (pc (1/2:ℝ))
open Moor
variable {M S J U₀ x₀' : ℝ} {e₁ e₂:Stern.Edge}
variable {l₀ l₃ y₂ y₃ r₂ r₃ : ℝ→ℝ} {π₀ π₁ π₂ π₃ μ₀ μ₁ μ₂ μ₃ : ps}
open Quay

/-- Both singleton centres are exchanged. The moving pair is exchanged
precisely for reflection in the plane normal to its axis. -/
structure Twins (m:ι→ℝ) (u:Row ι ℝ) (o i j k:ι) (π:Equiv.Perm ι) (b:Bool)
    : Prop extends Quad u o i j k where
  start : π o=if b then i else o
  finish : π i=if b then o else i
  left : π j=k
  right : π k=j
  weights : ∀ l,m (π l)=m l

lemma permutation (d:Quad u o i j k) (p:∀l,0<m l) (b:Bool)
    (g:Flip (share m o i) (share m i o) (parity b) (stamp m u o j Z W) (stamp m u o k Z W)):
    ∃ π:Equiv.Perm ι, Twins m u o i j k π b:=by
  have h:m j=m k:=g.mass
  have e:b=true→m o=m i:=by
    intro n
    subst b
    rcases g.swap with t|⟨_,t⟩
    · norm_num [parity] at t
    rw [share,share,add_comm (m i)] at t
    exact (div_left_inj₀ (add_pos (p o) (p i)).ne').mp t
  let π:Equiv.Perm ι:=if b then Equiv.swap o i * Equiv.swap j k else Equiv.swap j k
  have r:π o=if b then i else o:=by
    cases b <;> simp [π,Equiv.swap_apply_of_ne_of_ne d.oj d.swap.oj]
  have s:π i=if b then o else i:=by
    cases b <;> simp [π,Equiv.swap_apply_of_ne_of_ne d.ij d.swap.ij]
  have w:π j=k:=by
    cases b <;> simp [π,Equiv.swap_apply_of_ne_of_ne d.swap.oj.symm d.swap.ij.symm]
  have z:π k=j:=by
    cases b <;> simp [π,Equiv.swap_apply_of_ne_of_ne d.oj.symm d.ij.symm]
  refine ⟨π,d,r,s,w,z,?_⟩
  intro l
  rcases d.all l with a|a|a|a
  · rw [a,r];split
    · exact (e ‹_›).symm
    rfl
  · rw [a,s];split
    · exact e ‹_›
    rfl
  · rw [a,w,h]
  rw [a,z,h]

lemma twice (a:Z ⬝ᵥ Z=1) (b:Bool) (X:V ℝ) : move Z b (move Z b X)=X:=by
  have e:Z ⬝ᵥ move Z b X=parity b*(Z ⬝ᵥ X):=move_axis a b X
  conv_lhs =>
    rw [Tilt.move,Tilt.mirror,dotProduct_comm _ Z,a,e]
  cases b <;> simp only [move,Tilt.mirror,parity, Bool.false_eq_true,ite_false,ite_true,
    one_mul,neg_one_mul,dotProduct_comm X Z,a,div_one,mul_neg,neg_smul] <;> abel

lemma reverse_limit (a:Z ⬝ᵥ Z=1) (b:Bool)
    (h:Tendsto (fun s=>x s-move Z b (y s)) atTop (𝓝 0)):
    Tendsto (fun s=>y s-move Z b (x s)) atTop (𝓝 0):=by
  have f:Continuous (move Z b):=(linearMove Z b).continuous_of_finiteDimensional
  have p:=((f.tendsto _).comp h).neg
  rw [move_zero,neg_zero] at p
  refine p.congr (fun s=>?_ )
  simp only [Function.comp_apply,move_sub,twice a,neg_sub]

end Tern
