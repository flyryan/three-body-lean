module

public import Ridge.Hypothesis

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

def residue (m : ι → ℝ) (u : Row ι ℝ) (σ : Label → ι) (x y : V ℝ) (g : Profile) :=
  numerator (Sail.trace σ m u (angle u x) (angle u y) (angle u y) g)
    (Sail.trace σ m u (angle (force m u) x) (angle u y) (angle u y) g) g

lemma spread (s : Separate m I q v u) (l : Gives m q u b)
    (e : ∀ᶠ t in atTop,leanOn (q t)) (σ : Label → ι) :
    ∑ g∈bins m u,(residue m u σ x y g : ps)*invr g^5=0 := by
  have h := p.equation s l e σ
  rw [read_gather,show predicted m u=gather m u (fun g => invr g^3) from rfl,
    read_watch,read_watch,read_watch,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,
    ←Finset.sum_sub_distrib] at h
  refine (Finset.sum_congr rfl ?_).trans h
  intro g t
  rw [residue,form_head (branches s g t)]
  ring

lemma vanish (s : Separate m I q v u) (l : Gives m q u b)
    (e : ∀ᶠ t in atTop,leanOn (q t)) (σ : Label → ι)
    {g : Profile} (h : g∈bins m u) (w : mixed g) :
    let A := cut σ (rows m u g (angle u y))
    tri A (cut σ (angle u x)) (cut σ (angle u y))=0 ∧
      tri A (cut σ (angle (force m u) x)) (cut σ (angle u y))=0 := by
  obtain ⟨r,d₁,d₂⟩ := complex_root w
  have l' := isolate (f:=residue m u σ x y) (branches s) (by decide : 0<5)
    (p.spread s l e σ) h d₁ d₂
  exact numerator_kill d₁ d₂ l'
end Oriented

end Ridge
