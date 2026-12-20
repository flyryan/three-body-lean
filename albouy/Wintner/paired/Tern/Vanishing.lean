module

public import Tern.Common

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

lemma zero_sides (p:Shifted e e₁ M c h J J a b (beta e) χ)
    (s:Stern.Stretch J J 0 e) (q:Safe e) (d:orient e e₁≠0) (k:h≠J):
    cc (pc e.m*response (along e) (Moor.side e) (pc a) (pc b) (beta e))=0 ∧ cc χ=0:=by
  exact central_zero p.law k
    ((weighted_response (Cove.Weight.along_line s) (Cove.Weight.side_line s)
      (Cove.Weight.reciprocal s q) a b).scale e.m) (weighted_turn p s q d)

lemma normal_offset (p:Shifted e e₁ M c h J J a b (beta e) χ)
    (q:Safe e) (g:e.Good) (u:0<M) (t:c^2=1) (v:e.b≠0) (k:cc χ=0):
    e.a*a+e.b*b=0:=by
  have r:=congrArg cc (aligned_turn p)
  simp only [map_mul,map_pow,k,mul_zero,map_add,PowerSeries.constantCoeff_C,
    Moor.side,along,Reed.cc_line,Cove.inv_one q,map_ofNat] at r
  have h:0≤1+c:=by nlinarith [sq_nonneg (1+c)]
  have i:0<M+(1+c)*e.m:=add_pos_of_pos_of_nonneg u (mul_nonneg h g.mass.le)
  have w:c≠0:=by intro e;rw [e] at t;norm_num at t
  have j:=g.length
  apply (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp r.symm).resolve_left
    (neg_ne_zero.mpr w))).resolve_left i.ne')).resolve_left
  positivity

lemma cross_offset (q:Safe e) (g:e.Good) (n:e.a*a+e.b*b=0)
    (v:cc (pc e.m*response (along e) (Moor.side e) (pc a) (pc b) (beta e))=0):
    e.b*a+e.a*b=0:=by
  simp only [response,map_mul,map_pow,map_sub,map_add,PowerSeries.constantCoeff_C,
    Moor.side,along,Reed.cc_line,Cove.inv_one q,map_ofNat,n,mul_zero,sub_zero] at v
  have j:=g.length
  apply (mul_eq_zero.mp ((mul_eq_zero.mp v).resolve_left g.mass.ne')).resolve_left
  positivity

lemma Shifted.aligned (p:Shifted e e₁ M c h J J a b (beta e) χ)
    (s:Stern.Stretch J J 0 e) (q:Safe e) (d:orient e e₁≠0) (k:h≠J)
    (u:0<M) (t:c^2=1) (v:e.b≠0) (x:e.a^2≠e.b^2): a=0 ∧ b=0:=by
  obtain ⟨r,l⟩:=zero_sides p s q d k
  have i:=normal_offset p q s.toGood u t v l
  have j:=cross_offset q s.toGood i r
  constructor
  · apply (mul_eq_zero.mp (show (e.a^2-e.b^2)*a=0 from by
      linear_combination e.a*i-e.b*j)).resolve_left (sub_ne_zero.mpr x)
  apply (mul_eq_zero.mp (show (e.a^2-e.b^2)*b=0 from by
    linear_combination e.a*j-e.b*i)).resolve_left (sub_ne_zero.mpr x)

end Tern
