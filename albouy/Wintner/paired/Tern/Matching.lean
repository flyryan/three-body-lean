module

public import Tern.Orbit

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

/-- Projecting the angular estimate onto either perpendicular direction gives
a bound even after multiplying the transverse physical displacement by s. -/
lemma axis_bound (p:Look c z w f₀ f Z W N A) (l:Reed.Straight z w Z)
    (t:U ⬝ᵥ Z=0):Tendsto (fun s:ℝ=>s*(U ⬝ᵥ z (s^3))) atTop (𝓝 0):=by
  have a:=Harbor.limit_dot (tendsto_const_nhds (x:=U)) (l.2.comp Skiff.clock)
  rw [dotProduct_zero] at a
  have b:=((Skiff.scale p.toDuo p.toBinary.toCompass).pow 2).mul a
  rw [mul_zero] at b
  refine b.congr' ?_
  filter_upwards [scaled_axis p.toDuo U,eventually_gt_atTop (0:ℝ)] with s h hs
  simp only [Function.comp_apply,dotProduct_smul,dotProduct_sub,t,sub_zero,smul_eq_mul]
  rw [← mul_assoc, mul_right_comm, show direction z (s^3)=axis z s from rfl,←h,Dune.scaled,Dune.coord]
  field_simp

lemma on_axis (p:Look c z w f₀ f Z W N A) (l:Reed.Straight z w Z):
    Tendsto (fun s:ℝ=>s • (z (s^3)-move Z false (z (s^3)))) atTop (𝓝 0):=by
  apply limit_frame p.toView
  · unfold pr
    simp only [dotProduct_smul,smul_eq_mul,dotProduct_sub,move_axis p.toView.line,
      parity,Bool.false_eq_true,ite_false,one_mul,sub_self,mul_zero]
    exact tendsto_const_nhds
  all_goals
    have e:W ⬝ᵥ Z=0:=by rw [dotProduct_comm,p.toView.flat]
    unfold pr
    simp only [dotProduct_smul,smul_eq_mul,dotProduct_sub,move_orth e,
      move_orth p.toView.norm,parity,Bool.false_eq_true,ite_false,neg_mul,one_mul,sub_neg_eq_add,mul_add]
  · simpa only [add_zero] using (axis_bound p l e).add (axis_bound p l e)
  · simpa only [add_zero] using (axis_bound p l p.toView.norm).add (axis_bound p l p.toView.norm)

lemma two_legs (d:Quad u o i j k) (p:Study m I q v u)
    (w:StudyView m u o i q v Z W N (field m u o Z))
    (y:Photo Z W N (u j-u o) (u k-u o)) (h:Compatible m u Z)
    (l:Reed.Straight (Harbor.edge q o i) (Harbor.edge v o i) Z)
    (b:Bool)
    (g:Flip (share m o i) (share m i o) (parity b) (stamp m u o j Z W) (stamp m u o k Z W))
    (r:Pairing (legLine m u o j q) (legLine m u o k q) Z W N (parity b) α β 0 0):
    Tendsto (fun s:ℝ=>group m u o j q (s^3)-move Z b (group m u o k q (s^3)))
      atTop (𝓝 0):=by
  have f:=residual y.toView (x:=legLine m u o j q) (y:=legLine m u o k q) b
    r.a.third_limit_zero r.b.third_limit_zero (normal d p w y h l g r)
  refine f.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s a
  rw [smul_sub,←move_smul,unscale _ _ _ _ _ a,unscale _ _ _ _ _ a]

end Tern
