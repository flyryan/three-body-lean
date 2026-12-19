module

public import Shadow.Spread
public import Shadow.Vertical
public import Shadow.Factor

@[expose] public section
noncomputable section
namespace Shadow
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {b₁ c : ℝ} {k : ℝ}

open Sail

local notation "dp" => DualNumber ps
open TrivSqZeroExt
variable {q' v' : ℝ → Row ι ℝ} {b' : Row ι ℝ} {n : V ℝ}

open Ridge
variable {τ : Equiv.Perm ι} (p : Crown.Frame m u b x y z k)
variable (a : Crown.Pairing m u x y k τ)

namespace Motion
variable (o : ι)
local notation "B" => mirrorOf τ x b o
local notation "D" => angle (b-B) x
include p a

local notation "T" => tall m u y
local notation "Y₀" => angle u y
local notation "X₀" => angle u x
local notation "Z₀" => offset m u x k
local notation "hit" => Hit X₀ T Z₀
variable {g : Profile}

lemma vanish (d : Duo m I q v q' v' u b B) (j : g∈bins m u) (t : mixed g)
    (σ : Label→ι) :
    let A := cut σ (gradient m u Z₀ D Y₀ g)
    tri A (cut σ X₀) (cut σ Y₀)=0 ∧ tri A (cut σ (angle (force m u) x)) (cut σ Y₀)=0 := by
  obtain ⟨r,t₁,t₂⟩ := complex_root t
  have v := one_number d.first p d (first_match p a o) (pairing_y p a o d) σ j t₁ t₂
  obtain ⟨u₁,u₂⟩ := borders p d.first.away t
  have w := resolved p a o d
  rw [number,size_form w u u₁,size_form w u u₁,size_form w (force m u) u₂,
    size_form w (force m u) u₂] at v
  exact extinction t₁ t₂ v

lemma linear (d : Duo m I q v q' v' u b B) (j : g∈bins m u) (t : mixed g) :
    Ridge.Linear Y₀ (gradient m u Z₀ D Y₀ g) := by
  obtain ⟨σ,r⟩ := p.out
  exact Ridge.rank r (fun w=>(vanish p a o d j t w).1) (vanish p a o d j t σ).2

end Motion

end Shadow
