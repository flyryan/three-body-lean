module

public import Moor.Link

@[expose] public section
noncomputable section
namespace Moor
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
def meanPair (m:ι→ℝ) (o i j:ι) (Q:Row ι ℝ) (W:V ℝ) :=
  share m i o * (W ⬝ᵥ leg 1 (Q j-Q i))+share m o i * (W ⬝ᵥ leg 1 (Q j-Q o))
lemma force_pair (d:Quad u o i j k) (m:ι→ℝ) (Q:Row ι ℝ) (W:V ℝ):
    W ⬝ᵥ mean m u o (force m Q) =
    m j * meanPair m o i j Q W + m k * meanPair m o i k Q W:=by
  rw [external m u o,d.two_mean]
  simp only [d.remote_eq,dotProduct_smul,dotProduct_add,smul_eq_mul,meanPair,
    toward,leg,share,add_comm (m i) (m o)]
  ring

lemma force_single (d:Quad u o i j k) (pm:∀ i,0<m i) (Q:Row ι ℝ) (W:V ℝ):
    W ⬝ᵥ mean m u j (force m Q) =
    m k * (W ⬝ᵥ leg 1 (Q k-Q j)) - (m o+m i)*meanPair m o i j Q W:=by
  have l:=add_pos (pm o) (pm i)
  rw [d.unique_mean (pm _)]
  simp only [force,d.sum,sub_self,smul_zero,zero_add,dotProduct_smul,dotProduct_add,
    meanPair,share,add_comm (m i) (m o),leg,smul_eq_mul,dotProduct_sub,
    len_sub (Q o) (Q j),len_sub (Q i) (Q j)]
  field_simp
  ring

lemma hit_force (m:ι→ℝ) (u:Row ι ℝ) (q:ℝ→Row ι ℝ) (j:ι) (a:0<s):
    hit m u q j s=mean m u j (force m (point q s)):=by
  rw [point,force_rescale q m (by positivity),mean_scale,←pow_mul];rfl

lemma load_formula (d:Quad u o i j k) (pm:∀ i,0<m i) (q v:ℝ→Row ι ℝ) (Z W N:V ℝ):
    ∀ᶠ s in atTop,(trunk m u o j q v Z W N).Q s =
    m k*across q j k W s-((m o+m i+m j)*effect m o i j q W s+m k*effect m o i k q W s):=by
  filter_upwards [eventually_gt_atTop 0] with s a₁
  have e:(trunk m u o j q v Z W N).Q s=W ⬝ᵥ hit m u q j s-W ⬝ᵥ hit m u q o s:=by
    change s^6*coord (group m u o j (acc m q)) W s=_
    simp only [coord,group,hit,dotProduct_smul,dotProduct_sub,smul_eq_mul];ring
  rw [e,hit_force _ _ _ _ a₁,hit_force _ _ _ _ a₁,force_single d pm,force_pair d m]
  simp only [across,effect,meanLeg,Skiff.gap,meanPair]
  ring

end Moor
