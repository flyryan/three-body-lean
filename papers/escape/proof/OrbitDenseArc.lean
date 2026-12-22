import OrbitDenseAction

/-! A rational rotation arc with the prescribed initial direction. -/
namespace Three.OrbitDense
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.FullNormal _root_.Three.AxesPlane RealPhase.Fibre RealPhase.Data.Frame MvPolynomial _root_.Three.OrbitTest
variable {m : Data} {S : Set Snapshot} {h : ℝ} {ℓ : V ℝ}
  {p f : R} {Q W : Point} {a b c d k : ℝ}


def ca (Q : Point) (t : ℝ) := (4-size Q*t^2)/(4+size Q*t^2)
def sa (Q : Point) (t : ℝ) := 4*t/(4+size Q*t^2)
def arc (Q : Point) (t : ℝ) := rotate Q (ca Q t) (sa Q t)

lemma condition (Q : Point) (t : ℝ) : Angle Q (ca Q t) (sa Q t) := by
  have a : 0≤size Q := by
    unfold size dot3
    nlinarith [sq_nonneg (Circle.pole Q 0),sq_nonneg (Circle.pole Q 1),sq_nonneg (Circle.pole Q 2)]
  have b : 4+size Q*t^2≠0 := by positivity
  unfold Angle ca sa
  field_simp
  ring

lemma at_zero (Q : Point) : arc Q 0=Q := by
  norm_num [arc,ca,sa,rotate]

lemma ca_derivative (Q : Point) : HasDerivAt (ca Q) 0 0 := by
  have d := hasDerivAt_id' (0:ℝ)
  have e : HasDerivAt (fun t : ℝ => size Q*t^2) 0 0 := by
    simpa only [sq,mul_zero,zero_mul,add_zero] using (d.fun_mul d).const_mul (size Q)
  have y := ((hasDerivAt_const (0:ℝ) (4:ℝ)).sub e).div
    ((hasDerivAt_const (0:ℝ) (4:ℝ)).add e) (by norm_num)
  norm_num [ca] at y ⊢
  exact y

lemma sa_derivative (Q : Point) : HasDerivAt (sa Q) 1 0 := by
  have d := hasDerivAt_id' (0:ℝ)
  have e : HasDerivAt (fun t : ℝ => size Q*t^2) 0 0 := by
    simpa only [sq,mul_zero,zero_mul,add_zero] using (d.fun_mul d).const_mul (size Q)
  have y := (d.const_mul 4).div ((hasDerivAt_const (0:ℝ) (4:ℝ)).add e) (by norm_num)
  norm_num [sa] at y ⊢
  exact y

lemma arc_derivative (Q : Point) (i : Idx) :
    HasDerivAt (fun t : ℝ => arc Q t i) (direction Q i) 0 := by
  simpa only [arc,rotate,Pi.add_apply,Pi.smul_apply,smul_eq_mul,zero_mul,one_mul,zero_add]
    using ((ca_derivative Q).mul_const (Q i)).fun_add ((sa_derivative Q).mul_const (direction Q i))

end
end Three.OrbitDense
