module

public import LinePack.ExcludeHalf
public import LinePack.ExcludeFlat
public import LinePack.Run52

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
theorem no52 (K : Type) [Field K] [CharP K 67] : ¬Possible K 34 52 0 False := by
  have m : (67:K)=0 := by simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero K 67
  apply Half.exclude row52
  · intro x e u j
    norm_num [run52,linear] at j ⊢
    linear_combination 20*j + (-17*u - 15*x - 8*e)*m
  · intro x e z j
    norm_num [run52,quadratic] at j ⊢
    linear_combination -26*j + (7*z + 11*x^2 + 17*x*e + 2*e^2)*m
  · intro x e r s
    norm_num [run52,cubic,fourth] at r s
    have he : e^6=0 := by
      linear_combination (-3*x^3 - 13*x^2*e - 6*x*e^2 + 3*e^3)*r + (-17*x^2 - 2*x*e + 31*e^2)*s +
        (4*x^6 + 7*x^5*e + 18*x^4*e^2 + 13*x^3*e^3 - 11*x^2*e^4 - 3*x*e^5 - 18*e^6)*m
    have y:=power_zero he
    refine ⟨?_,y⟩
    rw [y] at r
    apply power_zero (n:=3)
    linear_combination 5*r + (-2*x^3)*m

end LinePack
