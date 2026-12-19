module

public import Shadow.Powers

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

lemma collect_zero (s : Separate m I q v u)
    (w : 4*watch σ (angle u x) (angle u y) (surge m u b) (angle u y)+
      watch σ (angle b x) (angle u y) (inferred m u) (angle u y)+
      watch σ (angle u x) (angle u y) (surgeRate m u b) (angle u y)-
      px*watch σ (angle (force m u) x) (angle u y) (surgeRate m u b) (angle u y)=0) :
    ∑ g∈bins m u,(number σ m u b x y g : ps)*invr g^7=0 := by
  rw [inspect_rise,inspect_rate,inspect_rate,read_gather,read_watch] at w
  have h : (-3:ps)≠0 := by
    intro z
    have t : pc (-(3:ℝ))=pc 0 := by rw [map_neg,map_ofNat,map_zero];exact z
    have u := PowerSeries.C_injective t
    norm_num at u
  apply mul_left_cancel₀ h
  rw [mul_zero]
  refine Eq.trans ?_ w
  simp only [mul_sum,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro g j
  rw [number,inscribe (branches s g j)]
  simp only [branch,thread,blend]
  ring

lemma one_number (s : Separate m I q v u)
    (p : Crown.Frame m u b x y z k) (d : Duo m I q v q' v' u b b')
    (l : ∀ i,b' i ⬝ᵥ z=b i ⬝ᵥ z) (f : ∀ i,angle (b-b') y i=0)
    (σ : Label→ι) (t : g∈bins m u) {v₀ : ℂ} (e : v₀.im≠0)
    (a : aeval v₀ (Horizon.curve g)=0) :
    aeval v₀ (number σ m u (b-b') x y g)=0 :=
  isolate (f:=number σ m u (b-b') x y) (branches s) (by decide : 0<7)
    (collect_zero s (rule p d l f σ)) t e a

end Shadow
