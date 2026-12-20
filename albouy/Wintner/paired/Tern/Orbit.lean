module

public import Tern.Normal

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

/-- Reflection has sign -1 on its axis. The half-turn has sign +1 there. -/
def parity (b:Bool):ℝ:=if b then -1 else 1

lemma frame (a:View Z W N) (X:V ℝ) :
    X=(Z ⬝ᵥ X) • Z+(W ⬝ᵥ X) • W+(N ⬝ᵥ X) • N:=by
  have h:N ⬝ᵥ (X-(N ⬝ᵥ X) • N)=0:=by
    rw [dotProduct_sub,dotProduct_smul,a.up,smul_eq_mul,mul_one,sub_self]
  have z:=a.horizontal h
  simp only [dotProduct_sub,dotProduct_smul,smul_eq_mul,dotProduct_comm Z N,
    dotProduct_comm W N,a.norm,a.normal,mul_zero,sub_zero] at z
  exact sub_eq_iff_eq_add.mp z

lemma limit_frame (a:View Z W N)
    (l₁:Tendsto (pr Z x) atTop (𝓝 0)) (l₂:Tendsto (pr W x) atTop (𝓝 0))
    (l₃:Tendsto (pr N x) atTop (𝓝 0)) : Tendsto x atTop (𝓝 0):=by
  have u:= ((l₁.smul (tendsto_const_nhds (x:=Z))).add
    (l₂.smul (tendsto_const_nhds (x:=W)))).add (l₃.smul (tendsto_const_nhds (x:=N)))
  simp only [zero_smul,add_zero] at u
  exact u.congr (fun s=>(frame a (x s)).symm)

lemma move_axis (a:Z ⬝ᵥ Z=1) (b:Bool) (X:V ℝ) :
    Z ⬝ᵥ move Z b X=parity b*(Z ⬝ᵥ X):=by
  cases b <;> simp only [Tilt.move,Tilt.mirror,parity,Bool.false_eq_true,ite_false,ite_true,
    dotProduct_neg,dotProduct_sub,dotProduct_smul,smul_eq_mul,a,dotProduct_comm X Z] <;> ring

lemma move_orth (a:U ⬝ᵥ Z=0) (b:Bool) (X:V ℝ) :
    U ⬝ᵥ move Z b X= -parity b*(U ⬝ᵥ X):=by
  cases b <;> simp only [Tilt.move,Tilt.mirror,parity,Bool.false_eq_true,ite_false,ite_true,
    dotProduct_neg,dotProduct_sub,dotProduct_smul,smul_eq_mul,a] <;> ring

lemma residual (a:View Z W N) (b:Bool)
    (l₁:Tendsto (fun s=>s^3*(pr Z x s-parity b*pr Z y s)) atTop (𝓝 0))
    (l₂:Tendsto (fun s=>s^3*(pr W x s- -parity b*pr W y s)) atTop (𝓝 0))
    (l₃:Tendsto (fun s=>s^3*(pr N x s- -parity b*pr N y s)) atTop (𝓝 0)) :
    Tendsto (fun s:ℝ=>s^3 • (x s-move Z b (y s))) atTop (𝓝 0):=by
  apply limit_frame a
  all_goals unfold pr
  · simpa only [pr,dotProduct_smul,dotProduct_sub,smul_eq_mul,move_axis a.line] using l₁
  · have e:W ⬝ᵥ Z=0:=by rw [dotProduct_comm,a.flat]
    simpa only [pr,dotProduct_smul,dotProduct_sub,smul_eq_mul,move_orth e] using l₂
  · simpa only [pr,dotProduct_smul,dotProduct_sub,smul_eq_mul,move_orth a.norm] using l₃

lemma unscale (m:ι→ℝ) (u:Row ι ℝ) (o j:ι) (q:ℝ→Row ι ℝ) {s:ℝ} (a:0<s):
    s^3 • legLine m u o j q s=group m u o j q (s^3):=by
  simp only [legLine,home,smul_sub,smul_smul,mul_inv_cancel₀ (pow_pos a 3).ne',
    one_smul,group]
end Tern
