module

public import Moor.Binary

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
def share (m:ι→ℝ) (o i:ι) := m o/(m o+m i)
omit [Fintype ι] in
lemma shares (p:∀j,0<m j) (o i:ι) : share m o i+share m i o=1:=by
  rw [share,share,add_comm (m i),←add_div,div_self (add_pos (p o) (p i)).ne']

lemma slips (d:Quad u o i j k) (p:Study m I q v u) (r:StudyView m u o i q v Z W N A):
    Moved (legLine m u o j q) (beam (Harbor.edge q o i)) (Skiff.gap q i j) (-share m o i)
    ∧ Moved (legLine m u o j q) (beam (Harbor.edge q o i)) (Skiff.gap q o j) (share m i o):=by
  apply eventually_and.mp
  filter_upwards [gap_shift r j,eventually_gt_atTop 0] with s a₁ a₂
  have f (k:ι) : Skiff.home m u q k s=mean m u k (point q s):=(mean_scale _ _ _ _ _).symm
  have mass:=add_pos (p.run.mass o) (p.run.mass i)
  rw [legLine,f,f,d.unique_mean (p.run.mass _),d.two_mean,beam,←a₁,
    smul_smul,smul_smul,div_mul_cancel₀ _ a₂.ne',div_mul_cancel₀ _ a₂.ne',
    share,share,add_comm (m i)]
  constructor <;> ext b <;>
    simp only [Skiff.gap,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.add_apply] <;>
    field_simp <;> ring

lemma ribbon_project (Z A X:V ℝ) :
    constV Z ⬝ᵥ ribbon X (-A)=Jetty.line (Z ⬝ᵥ X) (Z ⬝ᵥ A):=by
  rw [ribbon,dotProduct_sub,dotProduct_smul,smul_eq_mul,const_dot,const_dot,
      dotProduct_neg,map_neg,mul_neg,sub_neg_eq_add,Jetty.line,mul_comm px]

end Moor
