module

public import ThreeBody.SpatialTurningRegular

/-! # Undoing the change of scale at a nonzero parameter -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact
open Polynomial
namespace Turning

variable {l c d e k f g r : ℝ}

namespace Zero

/-- Pull coprimality back through a nonzero rescaling. We use the common
root test in arbitrary integral domain extensions of the real field. -/
lemma unscale {t s a : ℝ} (ht : t≠0) (ha : s*(d+e*(t^2*s))^2=t*a)
    (hc : IsCoprime (p (C l) (C (s*(k+f*(t^2*s)))) (C a) X)
      (q (C l) (C (s*(k+f*(t^2*s)))) (C (t^5*s^3)) (C (t*s)) X)) :
    IsCoprime (small (C l) (C d) (C e) (C k) (C f) (C (t^2*s)) X)
      (large (C l) (C k) (C f) (C (t^2*s)) X) := by
  rw [isCoprime_iff_aeval_ne_zero] at hc ⊢
  intro A _ _ _ r
  let φ := algebraMap ℝ A
  have ht' : φ t≠0 := (map_ne_zero_iff φ (algebraMap ℝ A).injective).mpr ht
  let x := φ (t⁻¹)*r
  have hx : r=φ t*x := by
    rw [show x=φ (t⁻¹)*r from rfl,←mul_assoc,←map_mul,mul_inv_cancel₀ ht,map_one,one_mul]
  have ha' := congrArg φ ha
  simp only [map_mul,map_pow,map_add] at ha'
  have hh := hc x
  simp only [small,large,p,q,map_mul,map_pow,map_add,map_neg,map_sub,map_ofNat,aeval_X,aeval_C]
    at hh ⊢
  change p (φ l) (φ s*(φ k+φ f*(φ t^2*φ s))) (φ a) x≠0 ∨
    q (φ l) (φ s*(φ k+φ f*(φ t^2*φ s))) (φ t^5*φ s^3) (φ t*φ s) x≠0 at hh
  change small (φ l) (φ d) (φ e) (φ k) (φ f) (φ t^2*φ s) r≠0 ∨
    large (φ l) (φ k) (φ f) (φ t^2*φ s) r≠0
  rw [hx,scale_p _ _ _ _ _ _ _ _ _ ha',scale_q]
  exact hh.imp (mul_ne_zero (pow_ne_zero _ ht')) (mul_ne_zero (pow_ne_zero _ ht'))

end Zero

end Turning
end ThreeBody.Space.Tidal.LongRange.Impact
