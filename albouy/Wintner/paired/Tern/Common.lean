module

public import Tern.Bend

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

open Cove (Weight)
open Cove.Weight
lemma weighted_response (p:Weight α J) (q:Weight β J)
    (k:Weight τ (-J)) (a b:ℝ):
    Weight (response α β (pc a) (pc b) τ) (-4*J):=by
  have x:Weight (α*pc a+β*pc b) J:=
    (p.mul (constant a) (add_zero _)).add (q.mul (constant b) (add_zero _))
  have y:Weight (β*pc a+α*pc b) J:=
    (q.mul (constant a) (add_zero _)).add (p.mul (constant b) (add_zero _))
  have w:Weight (3*τ^5) (5*(-J)):=by
    simpa using (k.power 5).coeff (n:=3)
  have v:Weight (5*α) J:=by simpa using p.coeff (n:=5)
  have d:Weight (5*α*β*τ^2) 0:= (v.prod q).mul (k.power 2) (by norm_num;ring)
  exact w.mul (y.sub (d.mul x (zero_add _))) (by ring)

lemma aligned_turn (p:Shifted e e₁ M c h J U₀ a b (beta e) χ) :
    factor e e₁ J U₀*χ=pc (-c)*(pc (M+(1+c)*e.m)*
      (3*Moor.side e^2*beta e^5*(along e*pc a+Moor.side e*pc b))):=by
  rw [p.turn]
  unfold loadStep loadBase changeW
  simp only [map_add,map_mul,map_neg,map_one]
  ring

lemma weighted_turn (p:Shifted e e₁ M c h J J a b (beta e) χ)
    (s:Stern.Stretch J J 0 e) (q:Safe e) (d:orient e e₁≠0):
    Weight χ (-4*J):=by
  have z:=along_line s
  have w:=side_line s
  have r:=reciprocal s q
  have x:Weight (along e*pc a+Moor.side e*pc b) J:=
    (z.mul (constant a) (add_zero _)).add (w.mul (constant b) (add_zero _))
  have y:Weight (3*Moor.side e^2) (2*J):=by simpa using (w.power 2).coeff (n:=3)
  have u:Weight (factor e e₁ J J) (J+J):=((linear J).scale _).prod (linear J)
  apply Weight.left (h:= -2*J) _ u (factor_nonzero d _ _) (by ring)
  rw [aligned_turn p]
  exact (((y.prod (r.power 5)).mul x (by norm_num;ring)).scale _).scale _

lemma central_zero (p:Cove.Reply 3 h J J α β) (e:h≠J)
    (v:Weight α (-4*J)) (w:Weight β (-4*J)):
    cc α=0 ∧ cc β=0:=by
  obtain ⟨_,_,_,_,_,r,s,u,k⟩:=p
  have f:=k.test r s u e v w (.inr ⟨rfl,rfl⟩)
  have a:=(k.bottom r s u).ratio
  rw [f] at a
  norm_num at a
  exact ⟨f,by linarith⟩

end Tern
