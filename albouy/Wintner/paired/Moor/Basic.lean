module

public import Moor.Product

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

lemma row_add (a:All f) (b:All g) (n:ℕ) :
    row (fun t=>f t+g t) n=row f n+row g n:=by
  have y:=((head a).add (head b)).all
  ext j
  rw [←row_eq y ((repr_fits a _).plus (repr_fits b _)) le_rfl]
  simp [row]

lemma row_sub (a:All f) (b:All g) (n:ℕ) :
    row (fun t=>f t-g t) n=row f n-row g n:=by
  have y:=((head a).sub (head b)).all
  ext j
  rw [←row_eq y ((repr_fits a _).minus (repr_fits b _)) le_rfl]
  simp [row]

lemma constant (a:ℝ) (h:0<n) : row (fun _=>a) n=0:=by
  ext j
  rw [←row_eq (Brine.fixed a).all (const_fit _ _) le_rfl,ite_eq_right (by omega)]
  simp

lemma row_scale (a:ℝ) (b:All g) (n:ℕ) :
    row (fun t=>a*g t) n=pc a*row g n:=by
  rw [row_mul (Brine.fixed a).all b,Finset.sum_eq_single_of_mem (0,n)
    (Finset.mem_antidiagonal.mpr (Nat.zero_add _)),row_base (Brine.fixed _)]
  intro x m h
  have e:=Finset.mem_antidiagonal.mp m
  rw [constant _ (by by_contra! t; exact h (Prod.ext (by dsimp;omega) (by dsimp;omega))),zero_mul]

lemma bump (a:All f) (n:ℕ) : row (fun t=>f t/t) (n+1)=row f n:=by
  ext j
  have e:=repr_fits a (n+3*j)
  rw [←row_eq (Read.shift a).all e.shift (by omega),←row_eq a e le_rfl]
  rw [show n+1+3*j=n+3*j+1 by omega]
  simp [shiftOp]

end Moor
