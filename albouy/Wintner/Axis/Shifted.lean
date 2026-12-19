module

public import Axis.FirstMoment

@[expose] public section
noncomputable section
namespace Axis
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation E Γ} {B : Subfield E} {x y z t : E} {r s : Γ}

variable {ι : Type} {A : Cluster ι B} {R : Rest ι B} {ξ P : E}


open Finset
namespace Conflict
variable [CharZero E] [IsAlgClosed E]
variable (u : Conflict v A R ξ y P)
include u
theorem m₂ (a : A.Ordinary) : A.m 2 ≠ 0 := by
  intro z
  apply different_moments (a:=fun i => A.w i * A.a i) A.ne A.inj
    (fun i hi => mul_ne_zero (A.wn i hi) (A.an i hi))
  intro j hj
  have c := A.cap
  have b : j≤3 := by omega
  by_cases f : j=0
  · simpa only [f,pow_zero,mul_one,pow_one,Cluster.k] using u.k₁ a
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero f
  have d : n≤2 := by omega
  have t : A.m n=0 := by
    have e := u.zeroth
    have g := u.first
    interval_cases n <;> assumption
  refine (sum_congr rfl ?_).trans t
  intro i hi
  rw [pow_succ',←mul_assoc,mul_assoc (A.w i) (A.a i),a i hi,mul_one]

theorem k₂ (a : A.Ordinary) : A.k 2≠0 := by
  intro z
  apply different_moments (a:=fun i => A.w i * A.a i^2) A.ne A.inj
    (fun i hi => mul_ne_zero (A.wn i hi) (pow_ne_zero _ (A.an i hi)))
  intro j hj
  have c := A.cap
  have b : j≤3 := by omega
  interval_cases j
  · simpa only [Cluster.k,pow_zero,mul_one] using z
  · refine (sum_congr rfl ?_).trans (u.k₁ a)
    intro i hi
    simp only [pow_one]
    linear_combination A.w i * A.a i * a i hi
  · refine (sum_congr rfl ?_).trans u.zeroth
    intro i hi
    rw [mul_assoc,←mul_pow,a i hi,one_pow,pow_zero]
  · refine (sum_congr rfl ?_).trans u.first
    intro i hi
    rw [pow_succ (A.p i) 2,←mul_assoc,mul_assoc (A.w i) _ _,←mul_pow,a i hi,one_pow,mul_one,pow_one]
end Conflict
end Axis
