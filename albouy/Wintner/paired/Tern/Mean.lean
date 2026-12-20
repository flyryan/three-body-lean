module

public import Tern.Gradient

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
lemma Twin.mix (p:Twin x y z w n r₀ r₁ Z W N c α β γ σ τ)
    (e:a+b=1) :
    Zip (meanLeg x y W a b) (signed (-c) (meanLeg z w W a b))
      (τ^3*β) (changeW α β γ σ τ):=by
  have h:pc b+pc a=1:=by rw [←map_add,add_comm,e,map_one]
  have t:= ((p.first.effect p.inv₀).scale b).add ((p.second.effect p.inv₁).scale a)
  refine (t.adjust ?_ ?_).same .rfl ?_
  · rw [←add_mul,h,one_mul]
  · rw [←add_mul,h,one_mul]
  filter_upwards with t
  unfold signed meanLeg
  ring

lemma row_signed (a:All r₀) (c:ℝ) (n:ℕ):row (signed c r₀) n=pc c*row r₀ n :=
  row_scale _ a _

lemma Twin.mixture (p:Twin x y z w n r₀ r₁ Z W N c α β γ σ τ)
    (e:a+b=1) :
    row (meanLeg x y W a b) 3+pc c*row (meanLeg z w W a b) 3=changeW α β γ σ τ:=by
  have u:=p.mix e
  have f:All (meanLeg z w W a b):=by
    apply (((Brine.fixed (-c)).mul u.right).congr _).all
    filter_upwards with t
    unfold signed
    rw [←mul_assoc,←sq,neg_sq,p.first.sign,one_mul]
  have h:=u.diff
  rw [row_signed f,map_neg,neg_mul,sub_neg_eq_add] at h
  exact h

lemma mirror (m:ℝ):
    gradient x y r₀ W m=gradient y x (fun t=> -r₀ t) W m:=by
  ext t
  simp only [gradient,div_neg,←neg_div,←mul_neg,←dotProduct_neg,neg_sub]

lemma mean_swap (e:a=b):meanLeg x y W a b=meanLeg y x W a b:=by
  ext t;unfold meanLeg;rw [e,add_comm]

end Tern
