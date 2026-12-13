module

public import ThreeBody.SpaceNewtonSwiftTerms
public import ThreeBody.SpaceNewtonPairs

/-! # Bound the degree-eight pole residual with two degree-three products. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

open Local
namespace Swift
variable {p q : Coeff} {a b c : ℤ} {i j : ℕ}

def bracket (p q : Coeff) :=
  plus (times 3 (mulZ (theta 0 p) q)) (times 2 (mulZ p (theta 0 q)))

def constant (n : ℕ) (p q : Coeff) : ℤ :=
  (p.headD 0)^3 * (q.headD 0)^2 - (n:ℤ)^8

/-- Majorize the full coefficient norm of p³q² − n⁸ by integrating
its derivative one monomial at a time. The large p²q factor is charged
by multiplication of three scalar norms. -/
def cap (n : ℕ) (p q : Coeff) : ℕ :=
  (constant n p q).natAbs + cost p * (cost p * (cost q * fee 0 (bracket p q)))

lemma residual_value (n : ℕ) (p q : Coeff) :
    ev (residual n p q) = fun x => ev p x ^ 3 * ev q x ^ 2 - (n:ℝ)^8 := by
  funext x
  simp only [residual,minus_ev,mulZ_ev,ev,Int.cast_pow,Int.cast_natCast]
  ring

lemma residual_head (n : ℕ) (p q : Coeff) :
    (residual n p q).headD 0 = constant n p q := by
  have he := congrFun (residual_value n p q) 0
  rw [ev_first,ev_first,ev_first] at he
  unfold constant
  exact_mod_cast he

lemma derivative_identity (n : ℕ) (p q : Coeff) (x : ℝ) :
    ev (theta 0 (residual n p q)) x =
      ev (convolution p (convolution p (convolution q (bracket p q)))) x := by
  have hd := ev_deriv (residual n p q) x
  rw [residual_value] at hd
  have hr := ((((ev_deriv p x).pow 3).mul ((ev_deriv q x).pow 2)).sub_const ((n:ℝ)^8))
  have ht := hd.unique hr
  simp only [theta_eval,ht,Pi.pow_apply,convolution_ev,bracket,plus_ev,times_ev,mulZ_ev]
  push_cast
  ring

theorem cost_le_cap (n : ℕ) (p q : Coeff) :
    cost (residual n p q) ≤ cap n p q := by
  rw [reconstruct,residual_head,cap,fee_congr 0 (fun x _ => derivative_identity n p q x)]
  refine Nat.add_le_add_left ?_ _
  exact (fee_product _ _ _).trans (Nat.mul_le_mul_left _ ((fee_product _ _ _).trans
    (Nat.mul_le_mul_left _ (fee_product _ _ _))))

end Swift

end Newton

end ThreeBody.Space
