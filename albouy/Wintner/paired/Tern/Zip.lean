module

public import Cove.Answer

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
/-- Two scalar expansions agree through row two. Keep the common
leading series and the difference at row three. -/
structure Zip (f g : ℝ → ℝ) (A D : ps) : Prop where
  left : Read f A
  right : Read g A
  next : row f 1 = row g 1
  last : row f 2 = row g 2
  diff : row f 3 - row g 3 = D

namespace Zip

lemma start (a : Bare r₀ α) (b : Bare r₁ α) :
    Zip r₀ r₁ α (row r₀ 3 - row r₁ 3) :=
  ⟨a.start,b.start,a.next.trans b.next.symm,a.last.trans b.last.symm,rfl⟩

lemma diag (a:Read r₀ α) : Zip r₀ r₀ α 0 := ⟨a,a,rfl,rfl,sub_self _⟩
lemma const (x:ℝ) : Zip (fun _=>x) (fun _=>x) (pc x) 0 := diag (Brine.fixed x)
lemma rev (p:Zip r₀ r₁ α β) : Zip r₁ r₀ α (-β) :=
  ⟨p.right,p.left,p.next.symm,p.last.symm,by rw [←p.diff,neg_sub]⟩

lemma same (p:Zip r₀ r₁ α β) (a:r₀=ᶠ[atTop] y₀) (b:r₁=ᶠ[atTop] y₁) :
    Zip y₀ y₁ α β := by
  exact ⟨p.left.congr a,p.right.congr b,
    by rw [←row_congr p.left.all a,←row_congr p.right.all b,p.next],
    by rw [←row_congr p.left.all a,←row_congr p.right.all b,p.last],
    by rw [←row_congr p.left.all a,←row_congr p.right.all b,p.diff]⟩

lemma add (p:Zip r₀ r₁ α β) (q:Zip y₀ y₁ γ σ) :
    Zip (fun s=>r₀ s+y₀ s) (fun s=>r₁ s+y₁ s) (α+γ) (β+σ) := by
  refine ⟨p.left.add q.left,p.right.add q.right,?_,?_,?_⟩
  · rw [row_add p.left.all q.left.all,row_add p.right.all q.right.all,p.next,q.next]
  · rw [row_add p.left.all q.left.all,row_add p.right.all q.right.all,p.last,q.last]
  rw [row_add p.left.all q.left.all,row_add p.right.all q.right.all,←p.diff,←q.diff]
  ring

lemma sub (p:Zip r₀ r₁ α β) (q:Zip y₀ y₁ γ σ) :
    Zip (fun s=>r₀ s-y₀ s) (fun s=>r₁ s-y₁ s) (α-γ) (β-σ) := by
  refine ⟨p.left.sub q.left,p.right.sub q.right,?_,?_,?_⟩
  · rw [row_sub p.left.all q.left.all,row_sub p.right.all q.right.all,p.next,q.next]
  · rw [row_sub p.left.all q.left.all,row_sub p.right.all q.right.all,p.last,q.last]
  rw [row_sub p.left.all q.left.all,row_sub p.right.all q.right.all,←p.diff,←q.diff]
  ring

lemma mul (p:Zip r₀ r₁ α β) (q:Zip y₀ y₁ γ σ) :
    Zip (fun s=>r₀ s*y₀ s) (fun s=>r₁ s*y₁ s) (α*γ) (α*σ+β*γ) := by
  refine ⟨p.left.mul q.left,p.right.mul q.right,?_,?_,?_⟩
  · rw [row₁ p.left.all q.left.all,row₁ p.right.all q.right.all,
      row_base p.left,row_base p.right,row_base q.left,row_base q.right,p.next,q.next]
  · rw [row₂ p.left.all q.left.all,row₂ p.right.all q.right.all,
      row_base p.left,row_base p.right,row_base q.left,row_base q.right,p.next,q.next,p.last,q.last]
  rw [row₃ p.left.all q.left.all,row₃ p.right.all q.right.all,
      row_base p.left,row_base p.right,row_base q.left,row_base q.right,p.next,q.next,p.last,q.last,
      ←p.diff,←q.diff]
  ring

lemma scale (p:Zip r₀ r₁ α β) (a:ℝ) :
    Zip (fun s=>a*r₀ s) (fun s=>a*r₁ s) (pc a*α) (pc a*β) := by
  simpa only [zero_mul,add_zero] using (Zip.const a).mul p

lemma adjust (p:Zip r₀ r₁ α β) (a:α=γ) (b:β=σ) : Zip r₀ r₁ γ σ :=
  a ▸ b ▸ p

end Zip

end Tern
