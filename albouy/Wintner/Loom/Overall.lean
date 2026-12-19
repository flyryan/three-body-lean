module

public import Loom.Rows

@[expose] public section
noncomputable section
namespace Loom
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding grav pivot_dot lever_dot angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
open Sail
local notation "dp" => DualNumber ps
open TrivSqZeroExt
variable {g : Profile} {n : V ℝ}
open Shadow
open Ridge
variable {L : Grid ι} {k a : ℝ} {h : Profile} {W : Row ι ℝ} {Z : ι→ℝ}

open Wake
variable {P : ι→ι→ℝ} {T : ι→ℝ}

variable (p : Wake.Deck m u b L x y z k a)
include p

lemma residual (q : Quiet m u y) :
    Linear (angle u y) (actOn m u (straightBin m u) (angle u y)) := by
  let Y := angle u y
  let S := (bins m u).filter mixed
  let F := interaction m u Y
  have w (g : Profile) : ∃ c : ℝ,g∈S →
      ∀ i j,sliceSum (oneBin m u g) F i-sliceSum (oneBin m u g) F j=c*(Y i-Y j) := by
    by_cases n : g∈S
    · obtain ⟨r,t⟩ := mem_filter.mp n
      obtain ⟨c,f⟩ := q g r t
      exact ⟨c,fun _=>f⟩
    exact ⟨0,fun h=>False.elim (n h)⟩
  choose c hc using w
  have f (i j) : splitSum m u F i-splitSum m u F j=(∑ g∈S,c g)*(Y i-Y j) := by
    rw [splitSum,splitSum,←sum_sub_distrib,sum_mul]
    exact sum_congr rfl fun g a=>hc g a i j
  refine ⟨k-∑ g∈S,c g,fun i j=>?_⟩
  have a := p.rate i j
  rw [←Sail.image,zero_mul,zero_add] at a
  change (∑ z,F i z)-(∑ z,F j z)=k*(Y i-Y j) at a
  rw [divide m u F,divide m u F] at a
  change sliceSum (straightBin m u) F i-sliceSum (straightBin m u) F j
    =(k-∑ g∈S,c g)*(Y i-Y j)
  linear_combination a-f i j

lemma overall {d : ℝ} (q : Quiet m u y) (t : angleTag a k d ∈ bins m u) :
    Linear (angle u y) (rows m u (angleTag a k d) (angle u y)) := by
  by_cases h : d=0
  · subst d
    rw [←funext (straight p)]
    exact residual p q
  exact q _ t ((angle_mixed p.distinct).mpr h)

lemma separate_mark (q : Quiet m u y) {d : ℝ} (t : angleTag a k d ∈ bins m u) :
    axial (site m u y) (flow m (stripe m u (angleTag a k d)) (site m u y)) := by
  unfold site
  rw [flow_level,piece]
  exact Linear.scalar (overall p q t) (sym _ _ _) p.mass

end Loom
