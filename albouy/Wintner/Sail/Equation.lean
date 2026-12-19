module

public import Sail.Stretch

@[expose] public section
noncomputable section
namespace Sail
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle interaction
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a b₁ c d : ℝ}

namespace Pitch
variable (p : Pitch m u L x y z a b₁ c d)
include p

lemma uniform' (e : ι) : ∀ i,u i ⬝ᵥ z=u e ⬝ᵥ z := by
  intro i
  exact sub_eq_zero.mp ((sub_dotProduct _ _ _).symm.trans (p.flat i e))

lemma equation (s : Separate m I q v u) (l : Gives m q u b)
    (e : ∀ᶠ t in atTop,leanOn (q t)) (f : aligned u b y z) (σ : Label → ι) :
    let A := watch σ (angle u x) (angle u y)
    4*A (predicted m u) (angle u y)+(1-px*pc a)*A (inferred m u) (angle u y)+
      px*pc c*A (inferred m u) (angle u x)=0 := by
  obtain ⟨P,Q,U,H⟩ := tilted_zero s l e (p.uniform' L.o) x y σ
  have r₁ := ribbon_pair p.first σ 1 0
  have r₂ := ribbon_pair p.second σ 0 1
  simp only [one_smul,zero_smul,zero_add,add_zero,map_one,map_zero] at r₁ r₂
  simp only [slice,shared f σ,shared_sheet f,r₁,r₂,varied p.second,cut_sum,cut_scale] at H
  rw [reduce] at H
  dsimp only [watch]
  linear_combination H

end Pitch

end Sail
