module

public import Foam.Euler

@[expose] public section
noncomputable section
namespace Foam
open Set Filter Topology Polynomial

local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
variable {a b f g w : ps}

lemma factor (n : f≠0) : ∃ (j : ℕ) (a : ps), a*f=px^j := by
  refine ⟨f.order.toNat,PowerSeries.Inv_divided_by_X_pow_order n,?_⟩
  have h := PowerSeries.X_pow_order_mul_divXPowOrder (f:=f)
  linear_combination -(PowerSeries.Inv_divided_by_X_pow_order n)*h+
    px^f.order.toNat*PowerSeries.Inv_divided_by_X_pow_order_leftInv n

lemma wedge_mul (a f g : ps) :
    (a*f)*tick (a*g)-(a*g)*tick (a*f)=a^2*(f*tick g-g*tick f) := by
  rw [tick_mul,tick_mul];ring

lemma proportional (n : f≠0) (h : f*tick g-g*tick f=0) :
    ∃ c : ℝ, g=pc c*f := by
  obtain ⟨j,u,z⟩ := factor n
  have e := wedge_mul u f g
  rw [h,mul_zero,z,tick_monomial] at e
  have r : tick (u*g)=pc (j:ℝ)*(u*g) := by
    apply PowerSeries.X_pow_mul_cancel (k:=j)
    linear_combination e
  obtain ⟨c,w⟩ := resonance j r
  have v : u≠0 := left_ne_zero_of_mul (z ▸ (pow_ne_zero j PowerSeries.X_ne_zero : px^j≠0) : u*f≠0)
  refine ⟨c,mul_left_cancel₀ v ?_⟩
  rw [w,←z,mul_left_comm]

/-- A derivative of a quotient of formal series has zero residue.
We only need the coefficient of X in X² (g/f)'. -/
lemma no_residue (n : f≠0) (h : px*(f*tick g-g*tick f)=f^2*w) :
    PowerSeries.coeff 1 w=0 := by
  obtain ⟨j,u,z⟩ := factor n
  have e : px^j*w=px*(tick (u*g)-pc (j:ℝ)*(u*g)) := by
    apply PowerSeries.X_pow_mul_cancel (k:=j)
    have t := wedge_mul u f g
    rw [z,tick_monomial] at t
    rw [←mul_assoc,←pow_two,←z,mul_pow, mul_assoc,←h,z]
    linear_combination -px*t
  have a := congrArg (PowerSeries.coeff (1+j)) e
  rw [PowerSeries.coeff_X_pow_mul,add_comm]
    at a
  rw [show px * (tick (u*g)-pc (j:ℝ)*(u*g))=
      px^1*(tick (u*g)-pc (j:ℝ)*(u*g)) by rw [pow_one],
      PowerSeries.coeff_X_pow_mul,map_sub,tick_coeff,PowerSeries.coeff_C_mul,sub_self] at a
  exact a

end Foam
