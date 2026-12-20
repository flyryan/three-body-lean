module

public import Tern.Stage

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

lemma sides_ne (d:e.Good) (s:Cove.Room e.r e e₁) (g:Flip a b c e e₁) :
    e.a^2≠e.b^2:=by
  intro v
  have w:=d.length
  have y:=d.size
  unfold Cove.Room at s
  have i:e₁.a=c*e.a:=by rw [g.axial,←mul_assoc,←sq,g.sign,one_mul]
  have l:e₁.b= -c*e.b:=by rw [g.cross,←mul_assoc,←sq,neg_sq,g.sign,one_mul]
  rw [i,l] at s
  rcases g.swap with u|⟨u,_⟩
  · rw [u] at s
    nlinarith [sq_pos_of_pos w]
  rw [u] at s
  nlinarith [sq_pos_of_pos w]

lemma cross_same (p₀:Study m I q v u) (n:View Z W N) (d:Quad u o i j k)
    (p:perpendicular N u) (w:Reed.Radius u (len (u k-u j))):
    beta (stamp m u j k Z W)=beta (stamp m u o j Z W):=by
  have c₁:=Reed.stretch p₀ w n (sub_ne_zero.mpr d.jk.symm) (p k j)
  have c₂:=Reed.stretch p₀ w n (sub_ne_zero.mpr d.jo) (p j o)
  have s:(stamp m u o j Z W).r=(stamp m u j k Z W).r:=w o j d.jo.symm
  rw [Moor.beta,Moor.beta,s,Reed.path_eq c₁,Reed.path_eq c₂]

lemma center_zero (d:Quad u o i j k) (p:Study m I q v u)
    (w:StudyView m u o i q v Z W N (field m u o Z))
    (y:Photo Z W N (u j-u o) (u k-u o))
    (g:Flip (share m o i) (share m i o) c (stamp m u o j Z W) (stamp m u o k Z W))
    (r:Reed.Radius u (len (u k-u j))):
    Pairing (legLine m u o j q) (legLine m u o k q) Z W N c
      (along (stamp m u o j Z W)) (Moor.side (stamp m u o j Z W)) 0 0:=by
  have v₁:=Reed.stretch p r y.toView y.first_ne y.one
  have v₂:=Reed.stretch p r y.toView y.last_ne y.two
  have a:=Cove.stage d p w y v₁ v₂
  have n:=d.plane y.one y.two
  obtain ⟨P,Q,_,l,h⟩:=stage_shift d p w n a g
  rw [cross_same p y.toView d n r] at h
  have i:=Cove.shape_grid y (rise m u o j) (rise m u o k) (m j) (m k)
  rw [sub_sub_sub_cancel_right,←r o j d.jo.symm] at i
  obtain ⟨r₁,r₂⟩:=h.aligned v₁ a.view.one a.view.chart.apart
    (Reed.distinct d p.run.mass r y.toView.line) a.fan.root g.sign
    (g.active a.fan).2 (sides_ne v₁.toGood i g)
  rwa [r₁,r₂,map_zero] at l

end Tern
