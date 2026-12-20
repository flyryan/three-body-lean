module

public import EqualStep.Distance

@[expose] public section
namespace EqualStep.Pack
open Finset

open Four Tilt
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {s : Site} {X : List ℝ} {x y z : Wire} {d : Data}
  {r a β δ t p w : ℝ} {P L N : Label→ps} {J : Label→Label→ps}
  {n m k : ℕ} {i j : Label} {f g : Jet} {b c : ps} {q : Rows}

lemma reciprocal_ok (hp : b^3*c^2=1) (hb : cf 0 b=1) (hc : cf 0 c=1)
    (a : Agrees s X n f b) :
    Agrees s X n (reciprocal s f n) c := by
  induction n with
  | zero =>
    intro k hk
    rw [Nat.eq_zero_of_le_zero hk,hc]
    exact Sound.unit _ _
  | succ n ih =>
    have d:=ih (a.lower (Nat.le_succ _))
    rw [reciprocal]
    apply d.more
    rw [Strait.drive hp hb]
    apply Sound.sum
    intro i l
    have g := ((a (i+1) l).multiply (d (n-i) (Nat.sub_le _ _))).fraction
      (-(3*((i:ℤ)+1)+2*↑(n-i:ℕ))) (2*(n+1))
    simpa only [Int.cast_neg,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_one,
      Int.cast_natCast,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,Strait.weight] using g

lemma MatrixAt.links_ok (a₀ : Script r a β δ t p w J P L N)
    (d₀ : Given s X d r a β δ t p w) (g : MatrixAt s X n q P L N)
    (e : i≠j) : Agrees s X n (links s d q n i j) (J i j) := by
  have h:=reciprocal_ok (Q_cube a₀ e) (Q_zero a₀ e) (H_zero a₀ e) (metric_agrees d₀ g i j)
  intro k l
  refine ((h k l).fraction 1 (width j i ^ 3)).congr ?_
  rw [H,PowerSeries.coeff_C_mul,Nat.cast_pow,width_eq,Int.cast_one,←mul_assoc,
    one_div_mul_cancel (pow_ne_zero 3 (abs_ne_zero.mpr (idx_ne e))),one_mul]

end EqualStep.Pack
