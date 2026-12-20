module

public import LinePack.ExcludeFlat
public import LinePack.Run56

@[expose] public section
noncomputable section
namespace LinePack
open LineGuard LineSeries Four Finset
open scoped Matrix Classical
open EqualStep.Pack (Site fits digits room joint upper promote fits_digits)
variable {K : Type} [Field K] [CharP K 67]

theorem no56 (K : Type) [Field K] [CharP K 67] : ¬Possible K 0 56 40 True := by
  have m : (67:K)=0 := by simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero K 67
  apply Flat.exclude row56 (66:K)
  · intro x e z j k
    norm_num [run56,pair] at j k ⊢
    constructor
    · linear_combination -11*j + (x^2)*m
    · linear_combination (-15)*j + (10)*k + (-7*z - 8*e^2)*m
  · intro x e j k
    norm_num [run56,pair] at k
    rw [show x^4=(x^2)^2 by ring,j] at k
    apply power_zero (n:=4)
    linear_combination (-7)*k + (23277*e^4)*m

end LinePack
