module

public import Ridge.Rank

@[expose] public section
noncomputable section
namespace Ridge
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
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a b₁ c d : ℝ} {k : ℝ}

open Sail

namespace Oriented
variable (p : Oriented m u b x y z k)
include p

lemma remaining (s : Separate m I q v u) (l : Gives m q u b)
    (e : ∀ᶠ t in atTop,leanOn (q t)) :
    Linear (angle u y) (actOn m u (straightBin m u) (angle u y)) := by
  let Y := angle u y
  let S := (bins m u).filter mixed
  let F := interaction m u Y
  have w (g : Profile) : ∃ c : ℝ,g∈S →
      ∀ i j,sliceSum (oneBin m u g) F i-sliceSum (oneBin m u g) F j=c*(Y i-Y j) := by
    by_cases n : g∈S
    · obtain ⟨r,t⟩ := mem_filter.mp n
      obtain ⟨c,f⟩ := p.linear s l e r t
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
end Oriented

end Ridge
