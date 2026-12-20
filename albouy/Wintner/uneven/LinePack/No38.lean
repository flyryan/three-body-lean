module

public import LinePack.ExcludeFlat
public import LinePack.Run38

@[expose] public section
noncomputable section
namespace LinePack
open LineGuard LineSeries Four Finset
open scoped Matrix Classical
open EqualStep.Pack (Site fits digits room joint upper promote fits_digits)
variable {K : Type} [Field K] [CharP K 67]

theorem no38 (K : Type) [Field K] [CharP K 67] : ¬Possible K 0 38 26 True := by
  have m : (67:K)=0 := by simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero K 67
  apply Flat.exclude row38 (16:K)
  · intro x e z j k
    norm_num [run38,pair] at j k ⊢
    constructor
    · linear_combination 16*j + (-5*x^2 - 16*e^2)*m
    · linear_combination (5)*j + (5)*k + (-5*x^2 - 2*z - 7*e^2)*m
  · intro x e j k
    norm_num [run38,pair] at k
    rw [show x^4=(x^2)^2 by ring,j] at k
    apply power_zero (n:=4)
    linear_combination (-29)*k + (1086*e^4)*m

end LinePack
