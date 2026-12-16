module

public import ThreeBody.SpatialTurningUnscale

/-! # A nonzero padded determinant at the exceptional angle -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact
open Polynomial
namespace Turning

variable {l c d e k f g r : ℝ}

namespace Zero
open Shape (const)

def P (l d e k f : ℝ) := small (const l) (const d) (const e) (const k) (const f) (C X) X
def Q (l k f : ℝ) := large (const l) (const k) (const f) (C X) X

lemma at_P (l d e k f g : ℝ) :
    atParam (P l d e k f) g=small (C l) (C d) (C e) (C k) (C f) (C g) X := by
  simp [P,atParam,small,p,const]

lemma at_Q (l k f g : ℝ) :
    atParam (Q l k f) g=large (C l) (C k) (C f) (C g) X := by
  simp [Q,atParam,large,q,const]

lemma nonzero (hl : l≠0) (hh : IsCoprime (atParam (P l d e k f) g) (atParam (Q l k f) g)) :
    resultant (atParam (P l d e k f) g) (atParam (Q l k f) g) 3 8 ≠ 0 := by
  have hr := resultant_ne_zero _ _ hh
  have hp : (atParam (P l d e k f) g).natDegree=3 := by
    rw [at_P,small,←map_mul,←map_add,←map_mul,←map_mul,←map_add,←map_pow,←map_mul]
    exact degree_p hl _ _
  have hq : (atParam (Q l k f) g).natDegree=6 := by
    rw [at_Q,large,←map_mul,←map_add,←map_mul,←map_pow]
    exact degree_q hl _ _ _
  rw [hp,hq] at hr
  have hc : (atParam (P l d e k f) g).coeff 3 ≠ 0 := by
    rw [←hp,coeff_natDegree,leadingCoeff_ne_zero]
    exact fun h => by simp [h] at hp
  rw [show 8=6+2 from rfl,resultant_add_right_deg _ _ _ _ _ hq.le]
  exact mul_ne_zero (pow_ne_zero _ hc) hr

lemma specialize (hl : l≠0) (hd : d≠0 ∨ k≠0) (e f : ℝ) :
    ∃ g : ℝ, IsCoprime (atParam (P l d e k f) g) (atParam (Q l k f) g) := by
  by_cases hh : d=0
  · have hk := hd.resolve_left (not_not.mpr hh)
    subst d
    obtain ⟨t,ht,hc⟩ := exists_good hl (C k+C f*X^2) (X^3*C e^2) (X^5) X
      (by simp [hk]) (by simp) (by simp)
    refine ⟨t^2*1,?_⟩
    rw [at_P,at_Q]
    apply unscale (a:=t^3*e^2) ht (by ring)
    simpa using hc
  obtain ⟨t,ht,hc⟩ := exists_good hl (X*(C k+C f*(X^2*X))) ((C d+C e*(X^2*X))^2)
    (X^5*X^3) (X*X) (by simp [hh]) (by simp) (by simp)
  refine ⟨t^2*t,?_⟩
  rw [at_P,at_Q]
  apply unscale (a:=(d+e*(t^2*t))^2) ht rfl
  simpa using hc

end Zero

end Turning
end ThreeBody.Space.Tidal.LongRange.Impact
