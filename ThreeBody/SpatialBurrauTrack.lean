module

public import ThreeBody.SpatialBurrauTurnLimit

/-! # A logarithmic position error for the escape ray -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Burrau
open Seven (masses initial)
variable {P Z : Triple3} {B C U W : E} {j : ℝ}

/-- The limiting velocity predicts the long-range relative position with a
logarithmic bound on the absolute error. -/
theorem Launch.track (h : Launch f D T) (H : MaximalFlight masses Q V D f)
    (hv : ∀ t ≥ T, ‖U - away (deriv f t)‖ ≤ 12/(28+(t-T))) (ht : T ≤ t) :
    ‖away (f t) - away (f T) - (t-T) • U‖ ≤ 12*log (1+(t-T)/28) := by
  have hh := displacement (m:=fun a => away (f a) - (a-T) • U)
    (g₀:= fun a => -(12 * log (28+(a-T)))) ht (by
      intro a ha
      have k := h.continue (h.forever H ha.1) ha.1
      have hd : 0 < 28+(a-T) := by linarith [ha.1]
      have hg : HasDerivAt (fun u => 28+(u-T)) 1 a :=
        ((hasDerivAt_id' a).sub_const T).const_add _
      have hm := (away_deriv (k.velocity a (right_mem_Icc.mpr ha.1))).sub
        (((hasDerivAt_id' a).sub_const T).smul_const U)
      refine ⟨_,_,hm,((hg.log hd.ne').const_mul 12).neg,?_⟩
      rw [one_smul,neg_neg,norm_sub_rev,←mul_div_assoc,mul_one]
      exact hv a ha.1)
  have hy : log (1+(t-T)/28) = log (28+(t-T)) - log 28 := by
    rw [show 1+(t-T)/28 = (28+(t-T))/28 by ring]
    exact Real.log_div (by linarith) (by norm_num)
  simp only [sub_self,zero_smul,sub_zero,add_zero] at hh
  rw [sub_right_comm,hy]
  linarith only [hh]

end Burrau

end ThreeBody.Space
