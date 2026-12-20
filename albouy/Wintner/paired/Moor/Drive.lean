module

public import Moor.Basic

@[expose] public section
noncomputable section
namespace Moor
open Set Filter Topology Brine Horizon Jetty
open scoped Classical Matrix ContDiff
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cc" => (PowerSeries.constantCoeff (R:=ℝ))
local notation "dc" => (PowerSeries.coeff (R:=ℝ) 1)
local notation "coef" => (PowerSeries.coeff (R:=ℝ))
variable {A B C₀ E F P Q T H : ps} {a b j c h t : ℝ}
variable {f g l z : ℝ→ℝ} {p q : Deck} {i n k m : ℕ}
open Polynomial

lemma seq_drive (a:All f) (b:All g) (w:Jetty.Flow f g) (i:ℕ) :
    3*seq g i=derivative (seq f i) - Polynomial.C (i:ℝ)*seq f i:=by
  have m:=((const_fit i 3).mul (repr_fits b i)).minus (repr_fits a i)
  have j:=m.raise (r:=1) (by decide) (Jetty.transform w) ((head a).lim.div_atTop tendsto_id)
  have e : Fits f (liftOp 1 (fun h=>convolution (fun n=>if n=0 then C 3 else 0)
      (seq g) h-seq f h)) i := by
    apply j.change
    refine (show Tiny i (fun _=>0) by simp [Tiny]).congr ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t n
    field_simp
    ring
  let u:Deck:=fun h=>convolution (fun n=>if n=0 then C 3 else 0) (seq g) h-seq f h
  have y : u i=3*seq g i-seq f i:=by
    unfold u convolution
    rw [Finset.sum_eq_single_of_mem (0,i) (Finset.mem_antidiagonal.mpr (Nat.zero_add _))]
    · simp [map_ofNat]
    intro x m z
    have h:=Finset.mem_antidiagonal.mp m
    have n:x.1≠0:=by intro w;exact z (Prod.ext w (by dsimp;omega))
    simp [n]
  have x:=primitive_eq (i+1) (Nat.succ_pos _) (u i)
  change Fits f (liftOp 1 u) i at e
  have h:=recover a e le_rfl
  rw [liftOp] at h
  rw [←h,Nat.cast_add,Nat.cast_one,map_add,map_one] at x
  rw [y] at x
  linear_combination -x

end Moor
