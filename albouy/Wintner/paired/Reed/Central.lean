module

public import Reed.Response

@[expose] public section
noncomputable section
namespace Reed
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
def Radius (u:Row ι ℝ) (r:ℝ) := ∀ i j,u i≠u j→len (u j-u i)=r

omit [Fintype ι] in
lemma certify (g:Quad u o i j k) (a:len (u j-u o)=r) (b:len (u k-u o)=r)
    (c:len (u k-u j)=r) : Radius u r:=by
  intro l h
  rcases g.all l with rfl|rfl|rfl|rfl <;> rcases g.all h with rfl|rfl|rfl|rfl <;>
    simp only [g.same,ne_eq,not_true_eq_false,false_implies,imp_true_iff,a,b,c] <;>
    intro <;> rw [len_sub] <;> assumption

def turn (m:ι→ℝ) (r:ℝ) := 3*((∑ l, m l)*r⁻¹^3)

lemma total_force (a:Radius u r) (m:ι→ℝ) (i:ι) :
    force m u i=∑ k,(m k*r⁻¹^3) • (u k-u i):=by
  apply Finset.sum_congr rfl
  intro k _
  by_cases h:u i=u k
  · rw [h,sub_self,smul_zero,smul_zero]
  rw [a i k h]

lemma rise_eq (a:Radius u r) (m:ι→ℝ) (i j:ι) :
    rise m u i j=turn m r • (u j-u i) := by
  rw [rise,total_force a,total_force a,←Finset.sum_sub_distrib]
  simp only [←smul_sub,sub_sub_sub_cancel_left,←Finset.sum_smul,←Finset.sum_mul,smul_smul]
  rw [neg_mul,neg_smul,←smul_neg,neg_sub];rfl

lemma force_diff (a:Radius u r) (m:ι→ℝ) (i j:ι) :
    force m u j-force m u i = (-turn m r/3) • (u j-u i):=by
  have h:=rise_eq a m i j
  rw [rise] at h
  apply_fun fun v:V ℝ=>(-3:ℝ)⁻¹ • v at h
  rwa [inv_smul_smul₀ (by norm_num : (-3:ℝ)≠0),smul_smul,
    show (-3:ℝ)⁻¹*turn m r= -turn m r/3 by ring] at h

end Reed
