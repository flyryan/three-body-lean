module

public import Tern.Lever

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

/-- Transverse projected load in the reflected frame. -/
def loadBase (M m c:ℝ) (α γ τ:ps) :=
  pc m*(γ^3*(pc c*α-α))-(pc (M+m)*(τ^3*α)+pc m*(pc c*(τ^3*α)))

def loadStep (M m c:ℝ) (β γ σ:ps) :=
  pc m*(-γ^3*(1+pc c)*β)-(pc M+(1-pc c)*pc m)*σ

lemma load_zip (d:Quad u o i j k) (pm:∀ j,0<m j) (me:m j=m k)
    (z:Zip (pr W (legLine m u o j q)) (signed c (pr W (legLine m u o k q))) α β)
    (h:c^2=1) (e:Read (invL (Skiff.gap q j k)) γ)
    (p:Zip (effect m o i j q W) (signed c (effect m o i k q W)) (τ^3*α) σ) (v:ℝ→Row ι ℝ)
    (Z N:V ℝ):
    Zip (trunk m u o j q v Z W N).Q (signed c (trunk m u o k q v Z W N).Q)
      (loadBase (m o+m i) (m j) c α γ τ) (loadStep (m o+m i) (m j) c β γ σ):=by
  refine (p.acc h (crossing d pm z h e) (m o+m i) (m j)).same ?_ ?_
  · filter_upwards [load_formula d pm q v Z W N] with s hs
    rw [←me] at hs
    exact hs.symm
  filter_upwards [load_formula d.swap pm q v Z W N] with s hs
  rw [←me] at hs
  exact congrArg (c*·) hs.symm

lemma trunk_project (m:ι→ℝ) (u:Row ι ℝ) (o j:ι) (q v:ℝ→Row ι ℝ) (Z W N:V ℝ) :
    (trunk m u o j q v Z W N).y=pr W (legLine m u o j q):=by
  funext s
  change coord (group m u o j q) W s/s^3=_
  simp only [pr,legLine,home,coord,group,dotProduct_smul,dotProduct_sub,smul_eq_mul]
  ring

lemma fixed_offset (p:Study m I q v u)
    (z:Zip (pr W (legLine m u o j q)) (signed c (pr W (legLine m u o k q))) α β)
    (e:W ⬝ᵥ (u j-u o)=c*(W ⬝ᵥ (u k-u o)))
    (h:Zip (trunk m u o j q v Z W N).Q (signed c (trunk m u o k q v Z W N).Q) γ σ):
    β=pc (cc β):=by
  rw [←trunk_project m u o j q v Z W N,←trunk_project m u o k q v Z W N] at z
  have d:Drive (trunk m u o j q v Z W N):=column_drive (p.toExterior.group_arc o j) _ _ _
  have l:Drive (trunk m u o k q v Z W N):=column_drive (p.toExterior.group_arc o k) _ _ _
  apply z.constant_offset (column_read p o j Z W N).v (column_read p o k Z W N).v _
    h d.y l.y d.v l.v
  change pc (W ⬝ᵥ (u j-u o))=pc c*pc (W ⬝ᵥ (u k-u o))
  rw [e,map_mul]

end Tern
