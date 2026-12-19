module

public import Shadow.Flow
public import Shadow.Transverse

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
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a b₁ c : ℝ} {k : ℝ}

open Sail

local notation "dp" => DualNumber ps
open TrivSqZeroExt
variable {q' v' : ℝ → Row ι ℝ} {b' : Row ι ℝ} {n : V ℝ}

lemma weighted_end (s : Separate m I q v u) (e : ∀ᶠ t in atTop,leanOn (q t))
    (σ : Label→ι) (x y z : V ℝ) :
    ∀ᶠ t in atTop, Horizon.weighted (1/t)
      (row (atScale q t ∘ σ) x) (row (atScale q t ∘ σ) y) (row (q t ∘ σ) z)
      (row (v t ∘ σ) x) (row (v t ∘ σ) y) (t • row (v t ∘ σ) z)
      (t^2 • row (force m (q t) ∘ σ) x) (t^2 • row (force m (q t) ∘ σ) y)
      (t^3 • row (force m (q t) ∘ σ) z)
      (t^3 • cut σ (change m (q t) (v t) x)) (t^3 • cut σ (change m (q t) (v t) y))
      (t^4 • cut σ (change m (q t) (v t) z))=0 := by
  obtain ⟨T,w⟩ := eventually_atTop.mp e
  filter_upwards [s.late,eventually_gt_atTop T,eventually_gt_atTop 0] with t a h ht
  have d (v : V ℝ) : row (atScale q t ∘ σ) v=t⁻¹ • row (q t ∘ σ) v :=
    row_scale_left (q t ∘ σ) v t⁻¹
  rw [d,d,balance ht.ne',instantaneous s.run a (x:=x) (y:=y) (z:=z)
    ((lt_mem_nhds h).mono (fun r b=>w r (le_of_lt b))),mul_zero]


namespace Duo
variable (d : Duo m I q v q' v' u b b')
include d

local notation "P" => board (predicted m u) (surge m u (b-b'))
local notation "H" => board (inferred m u) (surgeRate m u (b-b'))
local notation "lift" => duoCol (col (angle b z)) 0

lemma constraint (x y : V ℝ) (e : ∀ i,u i ⬝ᵥ z=r) (p : ∀ i,b' i ⬝ᵥ z=b i ⬝ᵥ z)
    (σ : Label→ι) :
    ∃ J K L : V dp, Horizon.weighted 0
      (couple (cut σ (shifted m u x)) (constV (cut σ (angle (b-b') x))))
      (couple (cut σ (shifted m u y)) (constV (cut σ (angle (b-b') y))))
      (couple (constV (cut σ (angle b z))) 0)
      (couple (constV (cut σ (angle u x))) 0)
      (couple (constV (cut σ (angle u y))) 0) 0 J K
      (cut σ (sheet P lift)) L
      (cut σ (sheet H (duoCol (shifted m u y) (col (angle (b-b') y)))+
        sheet P (duoCol (col (angle u y)) 0)))
      (cut σ (sheet H lift))=0 := by
  refine ⟨_,_,_,(weighted_twin (d.row_pos x σ) (d.row_pos y σ) (d.row_normal e p σ)
    (d.row_speed x σ) (d.row_speed y σ) (d.row_down e p σ)
    (d.acceleration x σ) (d.acceleration y σ) (d.up e p σ)
    (d.jerk x σ) (d.jerk y σ) (d.down e p σ)).zero ?_ ?_⟩
  · exact weighted_end d.first d.flat σ x y z
  · exact weighted_end d.second d.flat' σ x y z
end Duo

end Shadow
