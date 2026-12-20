module

public import Cove.Series

@[expose] public section
noncomputable section
namespace Cove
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
def Proportions (m:ι→ℝ) (u:Row ι ℝ) (o i j k:ι) (Z W:V ℝ) :=
  Balanced (share m o i) (share m i o) (stamp m u o j Z W) (stamp m u o k Z W)

lemma proportions (g:Quad u o i j k) (p:Study m I q v u)
    (w:StudyView m u o i q v Z W N (field m u o Z))
    (y:Photo Z W N (u j-u o) (u k-u o)) (h:Compatible m u Z):
    Proportions m u o i j k Z W:=by
  have e:=shape_grid y (rise m u o j) (rise m u o k) (m j) (m k)
  rw [sub_sub_sub_cancel_right] at e
  obtain ⟨a,b,c,x,v₀⟩:=g.lens p.run.mass y h
  have b₀:=stage g p w y x v₀
  by_cases u₁:Horizon.mixed (stamp m u o j Z W).path
  · exact b₀.view.mixed b₀.fan e u₁
  have e₁:len (u k-u o)=len (u k-u j):=b₀.fan.circle.mp u₁
  have e₂:len (u j-u o)=len (u k-u o):=b₀.fan.diagram.1
  have r:=Reed.certify g (e₂.trans e₁) e₁ rfl
  have d:=stage g p w y (Reed.stretch p r y.toView y.first_ne y.one)
    (Reed.stretch p r y.toView y.last_ne y.two)
  have k₀:cc (breadth (Harbor.edge q o i))≠0:=by rw [solid w];exact (pow_pos w.positive 2).ne'
  exact d.view.central d.fan e (e₂.trans e₁) k₀ (mass_positive p.run.mass _ _)
    (mass_positive p.run.mass _ _) (Reed.distinct g p.run.mass r y.toView.line)
    (Reed.rate_zero p r d.view.chart)

def Twin (X Y Z:V ℝ) (a b c d:ℝ) :=
  c=d ∧ (Y=(2*(Z ⬝ᵥ X)) • Z-X ∨ (a=b ∧ Y=X-(2*(Z ⬝ᵥ X)) • Z))

lemma reflect (p:∀ i,0<m i) (z:Proportions m u o i j k Z W) (y:Photo Z W N (u j-u o) (u k-u o)):
    Twin (u j-u o) (u k-u o) Z (m o) (m i) (m j) (m k):=by
  have x:=y.toView.horizontal y.one
  have v:=y.toView.horizontal y.two
  rcases z with ⟨l,z⟩
  refine ⟨l,?_⟩
  simp only [stamp,piece,share,add_comm (m i) (m o)] at z
  rcases z with ⟨a,b⟩|⟨a,b,c⟩
  · left
    rw [a,b] at x
    rw [neg_smul] at x
    rw [a,two_mul,add_smul]
    have g:=congrArg (fun P:V ℝ=> (Z ⬝ᵥ (u k-u o)) • Z +
      (Z ⬝ᵥ (u k-u o)) • Z - P) x
    rw [g]
    conv_lhs=>rw [v]
    abel
  right
  refine ⟨(div_left_inj₀ (add_pos (p o) (p i)).ne').mp c,?_⟩
  rw [a,b,neg_smul] at x
  rw [a,two_mul,add_smul,neg_smul]
  conv_lhs=>rw [v]
  conv_rhs=>lhs;rw [x]
  abel

end Cove
