module

public import Reed.Field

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
lemma stretch (p:Study m I q v u) (a:Radius u r)
    (n:View Z W N) (e:u j-u o≠0) (f:N ⬝ᵥ (u j-u o)=0) :
    Stern.Stretch (turn m r) (turn m r) 0 (stamp m u o j Z W):=by
  refine ⟨n.good (p.run.mass j) e f _,?_,?_⟩ <;>
    simp [stamp,piece,rise_eq a,dotProduct_smul]

lemma rate_zero (p:Study m I q v u) (a:Radius u r)
    (x:Quay.Chart (trunk m u o j q v Z W N) (trunk m u o k q v Z W N)
      (stamp m u o j Z W) (stamp m u o k Z W) (turn m r) (turn m r) 0) :
    Read (Quay.rate (trunk m u o j q v Z W N) (trunk m u o k q v Z W N)).c 0:=by
  obtain ⟨α,b,e⟩:=x.solve_left (second_read p a o j Z W N) (second_read p a o k Z W N)
  rw [x.first.side,x.second.side,line_scale,line_scale] at e
  have n:=Quay.factor_nonzero x.apart (turn m r) (turn m r)
  have y:Quay.factor (stamp m u o j Z W) (stamp m u o k Z W) (turn m r) (turn m r) ≠0:=
    fun z=>n (by rw [z,map_zero])
  suffices α=0 by rw [this] at b;exact b
  apply mul_left_cancel₀ y
  rw [e,mul_zero]
  simp only [stamp,piece,map_mul];ring

omit [Fintype ι] in
lemma path_eq (p:Stern.Stretch a a 0 e) : e.path=circle a:=by
  have k:=(p.toGood.length).ne'
  simp only [Stern.Edge.path,p.shift,p.side,zero_mul,add_zero,circle,Prod.mk.injEq]
  constructor
  · rw [div_eq_iff (pow_ne_zero 2 k)]
    rw [←p.toGood.size];ring
  rw [div_eq_iff (pow_ne_zero 2 k)]
  rw [←p.toGood.size];ring

end Reed
