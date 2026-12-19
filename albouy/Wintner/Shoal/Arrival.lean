module

public import Inlet.All

@[expose] public section
noncomputable section
namespace Shoal
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding cut Ready grav pivot_dot lever_dot angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r : ℝ} {i j : ι}
open Sail
variable {g : Profile} {n : V ℝ}
open Shadow
open Tide Reef Foam

local notation "bk" => PowerSeries (PowerSeries ℝ)
local notation "bc" => (PowerSeries.C (R:=ps))
local notation "bx" => (PowerSeries.X (R:=ps))
local notation "atₑ" => (PowerSeries.coeff (R:=ps))
local notation "cz" => PowerSeries ℂ
local notation "zc" => (PowerSeries.C (R:=ℂ))
local notation "zx" => (PowerSeries.X (R:=ℂ))
local notation "atₓ" => (PowerSeries.coeff (R:=ℂ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
variable {Q W : Row ι bk} {K : ι→ι→bk} {C D : ι→bk} {c : ℝ} {R : Graph}
variable {α : ℂ} {h : Profile} {F H : bk}
variable {J : Row ι ℂ} {A B : ℂ} {N : ℕ}
variable {c₁ c₂ c₃ : ℤ}
local notation "ve" => (V bk)
local notation "vz" => (V cz)
variable {L : Grid ι} {k a : ℝ}
open Wake
open Inlet
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
variable {f w t : ps} {p : ℤ}
lemma arrival {q : ℝ→ℝ} {w v b : ℝ} {A : bk}
    (s : Tendsto (fun t => q t - t*v + w*Real.log t) atTop (𝓝 b))
    (e : Read (fun t=>q t/t) A) :
    atₚ 0 (atₑ 1 A)=b := by
  let d : Horizon.Deck := fun n=>if n=0 then Polynomial.C v
    else Polynomial.C b-Polynomial.C w*Polynomial.X
  have i : Fits (fun t=>q t/t) d 1 := by
    constructor
    · intro n j
      rcases n with _|n
      · simp [d]
      simp only [d,Nat.succ_ne_zero,ite_false]
      apply le_trans (natDegree_sub_le _ _)
      rw [max_le_iff]
      exact ⟨by simp,(natDegree_mul_le).trans (by simp)⟩
    · unfold Tiny
      have l := s.sub_const b
      rw [sub_self] at l
      apply l.congr'
      filter_upwards [eventually_gt_atTop 0] with t et
      simp only [Horizon.cut,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
        d,ite_true,one_ne_zero,ite_false,pow_one,pow_zero,div_one,eval_sub,eval_C,eval_mul,eval_X]
      field_simp
      ring
  rw [←e.coeff i (j:=1) (k:=0) (by decide)]
  simp [d]

lemma datum (l : Chart q v Q W K) (o : Gives m q u b) (i : ι) (k : Idx) :
    atₚ 0 (atₑ 1 (Q i k))=b i k :=
  arrival (o i k) (by simpa only [scaled] using l.pos i k)

end Shoal
