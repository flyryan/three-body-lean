import PlaceLanding

/-! Normalization and logarithmic differentiation of a directed axis. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {E : Type} [Field E] {c : ℝ →+* E} {D F Z : E → E}
  {U V' X Y : V E} {r s a b : E}


def normed (x : V E) (r : E) := r⁻¹ • x

lemma unnorm (x : V E) (n : r≠0) : r • normed x r=x := by
  rw [normed,smul_smul,mul_inv_cancel₀ n,one_smul]

lemma nonzero (l : X≠0) (n : r≠0) : normed X r≠0 :=
  fun e => l (by rw [←unnorm X n,e,smul_zero])

lemma ratio_fixed (d : Law D) (n : b≠0) (l : D a*b=a*D b) : D (a/b)=0 := by
  have e := congrArg D (div_mul_cancel₀ a n)
  rw [prodD d] at e
  apply mul_right_cancel₀ n
  rw [zero_mul,eq_sub_of_add_eq e]
  apply sub_eq_zero.mpr
  apply mul_right_cancel₀ n
  rw [l,mul_right_comm,div_mul_cancel₀ _ n]

lemma still (d : Law D) (n : r≠0) (p : D r=a*r) (e : D ∘ X=a • X) :
    D ∘ normed X r=0 := by
  funext i
  change D (r⁻¹*X i)=0
  rw [←div_eq_inv_mul]
  exact ratio_fixed d n (by rw [show D (X i)=a*X i from congrFun e i,p];ring)

lemma lengthRate [CharZero E] (d : Law D) (n : r≠0)
    (l : r*r=X ⋆₃ X) (b : D ∘ X=a • X) : D r=a*r := by
  have e := congrArg D l
  rw [prodD d,dif_sq d,b,dot_mul,←l] at e
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero n)
  linear_combination e

end
end Three.Place
