module

public import Sail.Groups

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

def residue (σ : Label → ι) (m : ι → ℝ) (u : Row ι ℝ) (x y : V ℝ) (a c : ℝ) (g : Profile) :=
  let A := trace σ m u (angle u x) (angle u y)
  numerator (A (angle u y) g) (a*A (angle u y) g-c*A (angle u x) g) g

namespace Pitch
variable (p : Pitch m u L x y z a b₁ c d)
include p

lemma spectrum (s : Separate m I q v u) (l : Gives m q u b)
    (e : ∀ᶠ t in atTop,leanOn (q t)) (f : aligned u b y z) (σ : Label → ι) :
    ∑ g∈bins m u,(residue σ m u x y a c g : ps)*invr g^5=0 := by
  have h := p.equation s l e f σ
  dsimp only at h
  rw [read_gather,show predicted m u=gather m u (fun g => invr g^3) from rfl,
    read_watch,read_watch,read_watch,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ←Finset.sum_add_distrib,←Finset.sum_add_distrib] at h
  refine (Finset.sum_congr rfl ?_).trans h
  intro g k
  dsimp only [residue]
  rw [form_head (branches s g k),map_sub,map_mul,map_mul]
  ring

lemma mixed_kill (s : Separate m I q v u) (l : Gives m q u b)
    (e : ∀ᶠ t in atTop,leanOn (q t)) (f : aligned u b y z) (σ : Label → ι)
    {g : Profile} (h : g∈bins m u) (w : mixed g) :
    let A := trace σ m u (angle u x) (angle u y)
    A (angle u x) g=0 ∧ A (angle u y) g=0 := by
  obtain ⟨r,d₁,d₂⟩ := complex_root w
  have k := isolate (f:=residue σ m u x y a c) (branches s) (by decide : 0<5)
    (p.spectrum s l e f σ) h d₁ d₂
  dsimp only [residue] at k
  obtain ⟨u₁,u₂⟩ := numerator_kill d₁ d₂ k
  rw [u₁,mul_zero,zero_sub,neg_eq_zero] at u₂
  exact ⟨(mul_eq_zero.mp u₂).resolve_left p.tilt,u₁⟩

lemma governs (s : Separate m I q v u) (l : Gives m q u b)
    (e : ∀ᶠ t in atTop,leanOn (q t)) (f : aligned u b y z) :
    resolves m u L x ∧ resolves m u L y := by
  constructor
  · intro g h w
    exact hold p.hX p.hY p.base fun σ=>(p.mixed_kill s l e f σ h w).1
  intro g h w
  exact hold p.hX p.hY p.base fun σ=>(p.mixed_kill s l e f σ h w).2

end Pitch

end Sail
