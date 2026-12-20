import LineBalanceForces

/-! A rational relation forced at a positive Euler direction. -/
namespace Three.LineBalance
noncomputable section
open Polynomial
variable {a b c t q : ℝ}


/-- Euler's polynomial for the left, middle and right masses times gravity. -/
def quintic {L : Type*} [Field L] (a b c t : L) :=
  (a+b)*t^5+(3*a+2*b)*t^4+(3*a+b)*t^3-(b+3*c)*t^2-(2*b+3*c)*t-(b+c)

theorem Root.polynomial (r : Root a b c t) : quintic a b c t = 0 := by
  have h := r.ratio
  suffices quintic a b c t = t^2*(1+t)^2*turn a b c t by rw [this,r.central,mul_zero]
  unfold quintic turn second first Δ
  field_simp
  ring

/-- Powers up to the fourth are linearly independent over the chosen coefficient field. -/
def Five (K : Subfield ℝ) (t : ℝ) : Prop :=
  ∀ u v w d f : ℝ, u ∈ K → v ∈ K → w ∈ K → d ∈ K → f ∈ K →
    u*t^4+v*t^3+w*t^2+d*t+f=0 → u=0 ∧ v=0 ∧ w=0 ∧ d=0 ∧ f=0

/-- Only the coefficient of the second term in this rational dependence needs to vanish. -/
def Separate (a b c t : ℝ) : Prop :=
  ∀ i j k l : ℤ,
    (i:ℝ)*(a+b)+j*c*Δ t+k*(b+c)/t^3+l*(a+c)/(1+t)^3=0 → j=0

def Balance (a b c t : ℝ) (N : ℕ) (k K h g : ℤ) : Prop :=
  (k:ℝ)*slope a b c t =
    (a+b)*K+N*c*Δ t-(b+c)*h/t^3-(a+c)*g/(1+t)^3

theorem Separate.order {N : ℕ} {k K h g : ℤ} (r : Separate a b c t)
    (u : Balance a b c t N k K h g) : k=(N:ℤ) := by
  apply sub_eq_zero.mp
  apply r (k-K) _ (2*k+h) (2*k+g)
  unfold Balance slope at u
  push_cast
  linear_combination u

end
end Three.LineBalance
