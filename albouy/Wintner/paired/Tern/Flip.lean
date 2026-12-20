module

public import Tern.Loads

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
open Stern

/-- Reflection data of the leading singleton legs, including the
logarithmic correction required for the third shifted row. -/
structure Flip (a b c : ℝ) (e f:Edge) : Prop where
  sign : c^2=1
  mass : e.m=f.m
  size : e.r=f.r
  axial : e.a=c*f.a
  cross : e.b=(-c)*f.b
  step : e.x=c*f.x
  drift : e.y=(-c)*f.y
  swap : c=1 ∨ (c= -1 ∧ a=b)

lemma arrange (d:Fan M S J U₀ t e e₁) (p:Cove.Balanced a b e e₁) :
    ∃ c, Flip a b c e e₁ := by
  obtain ⟨x,y⟩:=p
  have z:=d.diagram.1
  have i : base M S e e₁=base M S e₁ e:=by rw [Stern.base,Stern.base,x,z]
  have l : Stern.cross S e=Stern.cross S e₁:=by rw [Stern.cross,Stern.cross,x,z]
  rcases y with ⟨u,v⟩|⟨u,v,w⟩
  · refine ⟨1,?_⟩
    constructor
    · norm_num
    · exact x
    · exact z
    · simpa only [one_mul] using u
    · simpa only [neg_mul,one_mul] using v
    · rw [d.left.along,d.right.along,i,l,u];ring
    · rw [d.left.across,d.right.across,i,l,v];ring
    · exact .inl rfl
  · refine ⟨-1,?_⟩
    constructor
    · norm_num
    · exact x
    · exact z
    · simpa only [neg_mul,one_mul] using u
    · simpa only [neg_neg,one_mul] using v
    · rw [d.left.along,d.right.along,i,l,u];ring
    · rw [d.left.across,d.right.across,i,l,v];ring
    · exact .inr ⟨rfl,w⟩

namespace Flip
variable (g:Flip a b c e e₁)
include g

lemma along_eq : along e=pc c*along e₁ := by
  rw [along,along,Jetty.line,Jetty.line,g.axial,g.step,map_mul,map_mul]
  ring

lemma side_eq : side e=pc (-c)*side e₁ := by
  rw [Moor.side,Moor.side,Jetty.line,Jetty.line,g.cross,g.drift,map_mul,map_mul]
  ring

lemma path_eq : e.path=e₁.path := by
  rw [Edge.path,Edge.path,g.axial,g.step,g.cross,g.drift,g.size,mul_pow,mul_pow,neg_sq,g.sign]
  rw [show c*e₁.a*(c*e₁.x)+ -c*e₁.b*(-c*e₁.y)=c^2*(e₁.a*e₁.x+e₁.b*e₁.y) by ring,g.sign,one_mul,one_mul,one_mul]

lemma beta_eq : beta e=beta e₁ := by rw [beta,beta,g.path_eq,g.size]

lemma active (d:Fan M S J U₀ t e e₁) : e.a≠0 ∧ e.b≠0:= by
  have l:e.a*e.b= -(c^2*(e₁.a*e₁.b)):=by rw [g.axial,g.cross];ring
  rw [g.sign,one_mul] at l
  have y:e.a*e₁.b-e.b*e₁.a=2*c*(e₁.a*e₁.b):=by rw [g.axial,g.cross];ring
  have p:e₁.a*e₁.b≠0:=by
    intro k
    exact d.live (by rw [y,k,mul_zero])
  exact mul_ne_zero_iff.mp (show e.a*e.b≠0 by rw [l];exact neg_ne_zero.mpr p)

lemma no_shear (d:Fan M S J U₀ t e e₁) : t=0 := by
  have p:=g.step
  rw [d.one.shift,d.two.shift,g.axial,g.cross] at p
  have v:t*e.b=0:=by rw [g.cross];linarith only [p]
  exact (mul_eq_zero.mp v).resolve_right (g.active d).2
end Flip

end Tern
