module

public import Loom.Kernel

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

namespace Gap
variable {L : Grid Label} {Z : Label→ℝ}

lemma cancel (L : Grid Label) (X Y : Label→ℝ) (s : ℝ) (i : Label) :
    L.err (X-s • Y) i=L.err X i-s*L.err Y i := by
  simp only [Grid.err,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma shift (t : ¬L.Holds Z) (V : Label→ℝ) : ∃ a : ℝ,L.Holds (V-a • Z) := by
  have A : L.o≠L.a := by
    intro e
    have s := L.o₁
    rw [e,L.a₁] at s;norm_num at s
  have C : L.o≠L.c := by
    intro e
    have s := L.o₂
    rw [e,L.c₂] at s;norm_num at s
  have P : L.a≠L.c := by
    intro e
    have s := L.a₁
    rw [e,L.c₁] at s;norm_num at s
  obtain ⟨d,b⟩ := All.complete A C P
  have h : L.err Z d≠0 := by
    intro u
    apply t
    intro i
    rcases b.cases i with e|e|e|e <;> rw [e]
    · simp [Grid.err,L.o₁,L.o₂]
    · simp [Grid.err,L.a₁,L.a₂]
    · simp [Grid.err,L.c₁,L.c₂]
    exact u
  refine ⟨L.err V d/L.err Z d,?_⟩
  intro i
  rcases b.cases i with e|e|e|e <;> rw [e]
  · simp [Grid.err,L.o₁,L.o₂]
  · simp [Grid.err,L.a₁,L.a₂]
  · simp [Grid.err,L.c₁,L.c₂]
  rw [cancel,div_mul_cancel₀ _ h,sub_self]

end Gap

end Loom
