module

public import LineDigits.Compare

@[expose] public section
namespace LineDigits
open Polynomial
variable {R : Type} [CommRing R]

open Pack
noncomputable section

def aux (j : ℕ) : Input :=
  ⟨lit 0,lit 0,lit (if j=0 then 1 else 0),
    lit (if j=1 then 1 else 0),lit (if j=2 then 1 else 0), lit 0⟩

def six (j : ℕ) : Input := if j<3 then select j else aux (j-3)

def entry {R : Type} [CommRing R] (x y z : R) (d i : ℕ) := read x y z (volume (six i) d)

def pivot (d i : ℕ) (w : ℤ) := (volume (six i) d + -(sign w)).check

lemma pivot_value {d i : ℕ} {a : ℤ} (x y z : R) (t : pivot d i a) :
    entry x y z d i = a := by
  have h:=checked x y z t
  rw [read_plus,read_neg,read_sign,←sub_eq_add_neg] at h
  exact sub_eq_zero.mp h

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

theorem p60 : pivot 6 0 (0) := by decide +kernel
theorem p61 : pivot 6 1 (0) := by decide +kernel
theorem p62 : pivot 6 2 (0) := by decide +kernel
theorem p63 : pivot 6 3 (4423680) := by decide +kernel
theorem p64 : pivot 6 4 (0) := by decide +kernel
theorem p65 : pivot 6 5 (0) := by decide +kernel
theorem p70 : pivot 7 0 (0) := by decide +kernel
theorem p71 : pivot 7 1 (0) := by decide +kernel
theorem p72 : pivot 7 2 (0) := by decide +kernel
theorem p74 : pivot 7 4 (-408748032) := by decide +kernel
theorem p75 : pivot 7 5 (0) := by decide +kernel
theorem p80 : pivot 8 0 (0) := by decide +kernel
theorem p81 : pivot 8 1 (0) := by decide +kernel
theorem p82 : pivot 8 2 (0) := by decide +kernel
theorem p85 : pivot 8 5 (-11098128384) := by decide +kernel
end

end LineDigits
