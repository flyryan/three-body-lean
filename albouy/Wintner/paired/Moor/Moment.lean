module

public import Moor.Force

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
def H₂ (a b M:ℝ) (γ:ps) (e e':Stern.Edge) :=
  -(pc (M+e.m)*E₂ a b γ e + pc e'.m*E₂ a b γ e')
lemma force_triple (d:Quad u o i j k) (p:Study m I q v u) (r:StudyView m u o i q v Z W N A)
    (n:perpendicular N u) :
    ∃ α,Triple (trunk m u o j q v Z W N).Q α 0
      (H₂ (share m o i) (share m i o) (m o+m i) (breadth (Harbor.edge q o i))
        (stamp m u o j Z W) (stamp m u o k Z W)):=by
  obtain ⟨_,v₀⟩:=cross_clear d p W
  have a:=effect_triple d p r n
  have b:=effect_triple d.swap p r n
  have y:=((v₀.scale (m k)).sub ((a.times (m o+m i+m j)).add (b.times (m k)))).congr
    (g:=(trunk m u o j q v Z W N).Q) ((load_formula d p.run.mass q v Z W N).mono fun _ h=>h.symm)
  simp only [mul_zero,add_zero,sub_zero,zero_sub] at y
  exact ⟨_,y⟩

structure Pillar (X:Quay.Path) (e:Stern.Edge) (α:ps):Prop where
  x:Bare X.x (along e)
  y:Bare X.y (side e)
  force:∃ β,Triple X.Q β 0 α

lemma support (d:Quad u o i j k) (p:Study m I q v u) (r:StudyView m u o i q v Z W N A)
    (n:perpendicular N u) :
    Pillar (trunk m u o j q v Z W N) (stamp m u o j Z W)
      (H₂ (share m o i) (share m i o) (m o+m i) (breadth (Harbor.edge q o i))
        (stamp m u o j Z W) (stamp m u o k Z W)):=
  ⟨(column_clear p o j Z W N).1,(column_clear p o j Z W N).2,force_triple d p r n⟩

open Quay
lemma pillar (h:Chart X₁ X₂ e g₀ a b c) (l:Pillar X₁ e α) (r:Pillar X₂ g₀ β) :
    Bare (det X₁ X₂) (factor e g₀ a b):=by
  have d:= (l.x.prod r.y).minus (l.y.prod r.x)
  have y:= h.det_read
  exact ⟨y,d.next,d.last⟩

lemma bending (h:Chart X₁ X₂ e g₀ a b c) (l:Pillar X₁ e α) (r:Pillar X₂ g₀ β) :
    let U:=rate X₁ X₂
    row U.c 1=0 ∧ factor e g₀ a b*row U.c 2=α*side g₀-side e*β:=by
  obtain ⟨_,u⟩:=l.force
  obtain ⟨_,v⟩:=r.force
  have n:=(u.mul r.y).sub (l.y.mul v)
  simp only [mul_zero,zero_mul,add_zero,zero_add,sub_zero] at n
  have t:=factor_nonzero h.apart a b
  obtain ⟨_,_,_,q,_,j,k⟩:=(pillar h l r).quotient (r₁:=(rate X₁ X₂).c) t n (by
    filter_upwards [h.valid] with s p
    exact mul_div_cancel₀ _ p)
  have z:factor e g₀ a b≠0:=fun i=>t (by rw [i,map_zero])
  exact ⟨q.next.trans ((mul_eq_zero.mp j).resolve_left z),by rw [q.last,k]⟩

end Moor
