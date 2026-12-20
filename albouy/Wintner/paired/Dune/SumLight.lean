module

public import Dune.Gradient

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
open Quay

lemma lighten (p:Light r) (e:r=ᶠ[atTop] r₀) : Light r₀ := by
  obtain ⟨A,h,a⟩:=p;exact ⟨A,h.congr e,a⟩

lemma light_zero : Light (fun _=>0) := by
  refine ⟨_,Brine.fixed _,?_⟩
  intro Ω h w P
  exact ⟨_,Pole.lower (Clear.fixed (P:=P) 0) (by decide : 0<3)⟩

lemma light_add (p:Light r) (u:Light r₀) : Light (fun t=>r t+r₀ t) := by
  obtain ⟨A,h,a⟩:=p;obtain ⟨B,g,b⟩:=u
  exact ⟨_,h.add g,Mild.add a b⟩

lemma light_sub (p:Light r) (u:Light r₀) : Light (fun t=>r t-r₀ t) := by
  obtain ⟨A,h,a⟩:=p;obtain ⟨B,g,b⟩:=u
  exact ⟨_,h.sub g,Mild.sub a b⟩

lemma light_const (a:ℝ) (p:Light r) : Light (fun t=>a*r t) := by
  obtain ⟨A,h,g⟩:=p
  exact ⟨_,(Brine.fixed a).mul h,Mild.mul (Regular.fixed a) g⟩

lemma light_sum (s:Finset ι) (r:ι→ℝ→ℝ) (h:∀ i∈s,Light (r i)) : Light (fun t=>∑ i∈s,r i t) := by
  induction s using Finset.induction_on with
  | empty => simpa using light_zero
  | @insert i s e ih =>
    simp_rw [Finset.sum_insert e]
    exact light_add (h i (Finset.mem_insert_self _ _))
      (ih fun j y=>h j (Finset.mem_insert_of_mem y))

lemma stroke_compose {X A:V ℝ} (u:Tops x (fun k=>pc (X k)+pc (A k)*px)) :
    Stroke x X A:=by
  intro i
  simp only [ribbon,constV,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,
    map_neg,mul_comm px,neg_mul,sub_neg_eq_add]
  exact u i

variable [Fintype ι]

lemma site_stroke (g:Study m I q v u) (j:ι) :
    Stroke (fun t=>point q t j) (u j) ((-3:ℝ) • force m u j) := by
  apply stroke_compose
  simpa only [Pi.smul_apply,smul_eq_mul,neg_mul,mul_neg] using g.readings.position j

lemma gap_stroke (g:Study m I q v u) (o j:ι) :
    Stroke (Skiff.gap q o j) (u j-u o) (rise m u o j) := by
  rw [rise,smul_sub];exact (site_stroke g j).wedge (site_stroke g o)

end Dune
