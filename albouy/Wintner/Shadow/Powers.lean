module

public import Shadow.Seventh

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

open Ridge
variable {A B : ι→ι→ℝ} {g : Profile} {D E : ι→ι→ps} {l : Profile → ps}

def thread (σ : Label→ι) (m : ι→ℝ) (u b : Row ι ℝ) (X Y : ι→ℝ) (l : Profile→ps) (g : Profile) :=
   l g*pc (size σ m u (pivot u b) X Y g)-px*(l g*pc (size σ m u (pivot (force m u) b) X Y g))

def branch (σ : Label→ι) (m : ι→ℝ) (u b : Row ι ℝ) (X Y : ι→ℝ) (g : Profile) :=
  steep g*pc (size σ m u (pivot u b) X Y g)-
    5*thread σ m u b X Y Horizon.angle g

lemma mid (σ : Label→ι) (m : ι→ℝ) (u b : Row ι ℝ) (X Y : ι→ℝ) (l : Profile→ps) :
    watch σ X Y (adjust m u (pivot u b) (pivot (force m u) b) l) Y =
      ∑ g∈bins m u,thread σ m u b X Y l g := by
  rw [adjust,watch_sub,watch_scale,bin_watch,bin_watch,mul_sum,←sum_sub_distrib]
  rfl

lemma inspect_rise (σ : Label→ι) (m : ι→ℝ) (u b : Row ι ℝ) (X Y : ι→ℝ) :
    watch σ X Y (surge m u b) Y =
      -3*∑ g∈bins m u,thread σ m u b X Y steep g := by
  rw [surge_eq,watch_scale,mid]

lemma inspect_rate (σ : Label→ι) (m : ι→ℝ) (u b : Row ι ℝ) (X Y : ι→ℝ) :
    watch σ X Y (surgeRate m u b) Y =
      -3*∑ g∈bins m u,branch σ m u b X Y g := by
  rw [rate_eq,watch_scale,watch_sub,bin_watch,watch_scale,mid,Finset.mul_sum,
    ←sum_sub_distrib]
  rfl

def number (σ : Label→ι) (m : ι→ℝ) (u b : Row ι ℝ) (x y : V ℝ) (g : Profile) :=
  atom (size σ m u (pivot u b) (angle u x) (angle u y) g)
    (size σ m u (pivot u b) (angle (force m u) x) (angle u y) g)
    (size σ m u (pivot (force m u) b) (angle u x) (angle u y) g)
    (size σ m u (pivot (force m u) b) (angle (force m u) x) (angle u y) g)
    (Sail.trace σ m u (angle b x) (angle u y) (angle u y) g) g

end Shadow
