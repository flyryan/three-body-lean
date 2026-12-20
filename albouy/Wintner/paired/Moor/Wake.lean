module

public import Moor.Slip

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
def along (e:Stern.Edge) := line e.a e.x
def side (e:Stern.Edge) := line e.b e.y
def beta (e:Stern.Edge) := pc e.r⁻¹*invr e.path

lemma pairs (d:Quad u o i j k) (p:Study m I q v u) (r:StudyView m u o i q v Z W N A)
    (n:perpendicular N u):
    let e:=stamp m u o j Z W
    Two (Skiff.gap q i j) (Skiff.gap q o j) W (share m o i) (share m i o)
      (along e) (side e) (breadth (Harbor.edge q o i)) (beta e):=by
  have c₁:=leg_clear p o j
  have c₂:=pair_clear r
  have h:=r.toView
  have wl:W ⬝ᵥ Z=0:=by rw [dotProduct_comm,h.flat]
  have b:=Dune.split d p r
  have t:=(slips d p r)
  have s₁:=t.1.wave c₁ c₂ wl h.line
    (show Read (invL (Skiff.gap q i j)) (beta (stamp m u o j Z W)) from
      (b.one.inverse h (n _ _) (normal_rise n _ _ _) (m j) b.apart).2)
    ((b.one.lim.eventually_ne b.apart).mono fun _ e=>(len_pos e).ne')
  have s₂:=t.2.wave c₁ c₂ wl h.line
    (show Read (invL (Skiff.gap q o j)) (beta (stamp m u o j Z W)) from
      (b.two.inverse h (n _ _) (normal_rise n _ _ _) (m j) b.apart).2)
    ((b.two.lim.eventually_ne b.apart).mono fun _ e=>(len_pos e).ne')
  simp only [ribbon_project] at s₁ s₂
  exact ⟨shares p.run.mass _ _,_,s₁,s₂⟩

def T₁ (a b:ℝ) (γ:ps) (e:Stern.Edge) :=
  pc (e.m*(a-b))*γ*swell (beta e) (along e) (side e)
def T₂ (a b:ℝ) (γ:ps) (e:Stern.Edge) :=
  -pc (e.m*(a^3+b^3))*γ^2*plume (beta e) (along e) (side e)
def T₀ (e:Stern.Edge) := -pc e.m*ripple (beta e) (along e) (side e)

lemma source_triple (d:Quad u o i j k) (p:Study m I q v u) (r:StudyView m u o i q v Z W N A)
    (n:perpendicular N u) :
    let e:=stamp m u o j Z W
    let γ:=breadth (Harbor.edge q o i)
    Triple (source m o i j q Z W) (T₀ e) (T₁ (share m o i) (share m i o) γ e)
      (T₂ (share m o i) (share m i o) γ e):=by
  have h:=r.toView
  have wl:W ⬝ᵥ Z=0:=by rw [dotProduct_comm,h.flat]
  have v:=Dune.split d p r
  exact (pairs d p r n).jump (bright r) (solid_ne r) r.scaled_ne
    (v.response wl
      (v.one.inverse h (n _ _) (normal_rise n _ _ _) (m j) v.apart).2
      (v.two.inverse h (n _ _) (normal_rise n _ _ _) (m j) v.apart).2 (m j)).all

end Moor
