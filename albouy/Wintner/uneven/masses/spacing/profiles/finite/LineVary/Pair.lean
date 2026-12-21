module

public import LineRadial.Rank

@[expose] public section
namespace LineVary
noncomputable section
open LineRadial PowerSeries Finset
variable {A K : Type} [CommRing A] [CommRing K]


/-- A choice of parameter value and first derivative there. -/
structure Pair (A K : Type) [CommRing A] [CommRing K] where
  atV : A →+* K
  slope : A →+ K
  mul (x y : A) : slope (x*y)=slope x * atV y + atV x * slope y

namespace Pair
variable (q : Pair A K)

@[simp] lemma one : q.slope 1 = 0 := by
  have t:=q.mul 1 1
  rw [one_mul,map_one q.atV,mul_one,one_mul] at t
  exact (add_left_cancel (show q.slope 1+q.slope 1=q.slope 1+0 by
    rw [add_zero]; exact t.symm))

@[simp] lemma nat (i : ℕ) : q.slope (i:A)=0 := by
  induction i with
  | zero => simp
  | succ n h => simp [h]

@[simp] lemma two : q.slope 2 = 0 := by simpa using q.nat 2

def up := PowerSeries.map q.atV

def diff : A⟦X⟧ →+ K⟦X⟧ where
  toFun x := PowerSeries.mk (fun n => q.slope (coeff n x))
  map_zero' := by
    apply PowerSeries.ext
    intro n
    simp
  map_add' x y := by
    apply PowerSeries.ext
    intro n
    simp

lemma up_coeff (n : ℕ) (x : A⟦X⟧) : coeff n (q.up x)=q.atV (coeff n x) := rfl
lemma diff_coeff (n : ℕ) (x : A⟦X⟧) : coeff n (q.diff x)=q.slope (coeff n x) := by simp [diff]

lemma diff_mul (x y : A⟦X⟧) : q.diff (x*y)=q.diff x*q.up y+q.up x*q.diff y := by
  apply PowerSeries.ext
  intro n
  simp only [diff_coeff,times,map_add,LineScale.cv,map_sum,mul,sum_add_distrib,row,up_coeff]

lemma diff_C (r : A) : q.diff (C r)=C (q.slope r) := by
  apply PowerSeries.ext
  intro n
  rw [diff_coeff,coeff_C,coeff_C]
  split <;> simp

lemma up_C (r : A) : q.up (C r)=C (q.atV r) := PowerSeries.map_C _ _

lemma diff_one : q.diff 1=0 := by
  simpa using q.diff_C 1

lemma diff_square (x : A⟦X⟧) : q.diff (x^2)=2*q.up x*q.diff x := by
  rw [pow_two,diff_mul]
  ring1

lemma diff_cube (x : A⟦X⟧) : q.diff (x^3)=3*q.up x^2*q.diff x := by
  rw [pow_succ,diff_mul,diff_square,map_pow]
  ring1

end Pair

end

end LineVary
