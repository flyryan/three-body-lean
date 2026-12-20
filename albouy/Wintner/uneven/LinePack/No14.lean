module

public import LinePack.ExcludeHalf
public import LinePack.ExcludeFlat
public import LinePack.Run14

@[expose] public section
noncomputable section
namespace LinePack
open LineGuard LineSeries Four Finset
open scoped Matrix Classical
open EqualStep.Pack (Site fits digits room joint upper promote fits_digits)
variable {K : Type} [Field K] [CharP K 67]

/- The two homogeneous remainders generate a multiple of the sixth
power of e, with unit multiplier. The cubic is nonzero at infinity. -/
set_option maxHeartbeats 1400000 in
theorem no14 (K : Type) [Field K] [CharP K 67] : ¬Possible K 34 14 0 False := by
  have m : (67:K)=0 := by simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero K 67
  apply Half.exclude row14
  · intro x e u j
    norm_num [run14,linear] at j ⊢
    linear_combination 31*j + (-6*u - 29*x - 12*e)*m
  · intro x e z j
    norm_num [run14,quadratic] at j ⊢
    linear_combination 20*j + (-17*z - 3*x^2 - 14*x*e - 17*e^2)*m
  · intro x e r s
    norm_num [run14,cubic,fourth] at r s
    have he : e^6=0 := by
      linear_combination (-32*x^3 - 2*x^2*e - 2*x*e^2 - 25*e^3)*r + (23*x^2 + 32*x*e - 12*e^2)*s +
        (x^6 - 10*x^5*e - 31*x^4*e^2 + 14*x^3*e^3 + 10*x^2*e^4 - 18*x*e^5 + 22*e^6)*m
    have y:=power_zero he
    refine ⟨?_,y⟩
    rw [y] at r
    apply power_zero (n:=3)
    linear_combination -2*r + (1*x^3)*m

end LinePack
