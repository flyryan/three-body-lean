module

public import Tern.Axis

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
variable {f₀ g : ℝ→V ℝ} {σ τ κ χ : ps}
local notation "hh" => (pc (1/2:ℝ))
open Moor
variable {M S J U₀ x₀' : ℝ} {e₁ e₂:Stern.Edge}
variable {l₀ l₃ y₂ y₃ r₂ r₃ : ℝ→ℝ} {π₀ π₁ π₂ π₃ μ₀ μ₁ μ₂ μ₃ : ps}
def step (x y:ℝ→V ℝ) (r₀:ℝ→ℝ) (W:V ℝ) (t:ℝ):=
  t*((W ⬝ᵥ y t)-(W ⬝ᵥ x t))/r₀ t

def lead (x y n:ℝ→V ℝ) (Z:V ℝ) (t:ℝ):=(invL x t+invL y t)*(Z ⬝ᵥ n t)
def cap (x y n:ℝ→V ℝ) (t:ℝ):=
  ((n t ⬝ᵥ x t)+(n t ⬝ᵥ y t))*(invL x t^2*invL y t^2)*
    (invL x t^2+invL x t*invL y t+invL y t^2)

/-- One endpoint observed from either end of the small segment. -/
structure Segment (x y n:ℝ→V ℝ) (r₀:ℝ→ℝ) (Z W:V ℝ) (α τ:ps):Prop where
  a : Read (invL x) τ
  b : Read (invL y) τ
  ax : ∀ᶠ t in atTop, x t≠0
  by_ : ∀ᶠ t in atTop, y t≠0
  base : Read (Dune.slope x y r₀) (3*α*τ^5)
  size : ∀ᶠ t in atTop,lead x y n Z t*Dune.slope x y r₀ t=cap x y n t
  diff : Read (step x y r₀ W) 0
  rise : ∀ᶠ t in atTop, pr Z n t*step x y r₀ W t=pr W n t

lemma segment (p:Dune.Slice x y n r₀ r₁ X A Z) (v:View Z W N)
    (a:Read (invL x) τ) (b:Read (invL y) τ):
    Segment x y n r₀ Z W (line (Z ⬝ᵥ X) (Z ⬝ᵥ A)) τ:=by
  have u:=p.one.lim.eventually_ne p.apart
  have w:=p.two.lim.eventually_ne p.apart
  refine ⟨a,b,u,w,p.slope_read a b,chord_eq (u.and (w.and (p.shift.and (p.weight.and p.positive)))),
    p.increments (by rw [dotProduct_comm,v.flat]),?_⟩
  filter_upwards [p.shift,p.weight,p.positive] with t e h k
  have s:=congrArg (fun Y=>W ⬝ᵥ Y) e
  simp only [dotProduct_smul,dotProduct_sub,smul_eq_mul] at s
  unfold pr step
  rw [←mul_div_assoc,div_eq_iff k,h]
  linear_combination (Z ⬝ᵥ n t)*s

lemma Segment.rev (p:Segment x y n r₀ Z W α τ):
    Segment y x n (fun t=> -r₀ t) Z W α τ:=by
  have f:Dune.slope y x (fun t=> -r₀ t)=Dune.slope x y r₀:=by
    ext t
    simp only [Dune.slope,div_neg,←neg_div,←mul_neg,neg_sub]
  have g:step y x (fun t=> -r₀ t) W=step x y r₀ W:=by
    ext t
    simp only [step,div_neg,←neg_div,←mul_neg,neg_sub]
  refine ⟨p.b,p.a,p.by_,p.ax,by rw [f];exact p.base,?_,by rw [g]; exact p.diff,?_⟩
  · filter_upwards [p.size] with t h
    rw [f]
    unfold lead cap at h ⊢
    linear_combination h
  rw [g];exact p.rise

end Tern
