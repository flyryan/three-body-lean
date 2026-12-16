module

public import ThreeBody.SpatialTurningOrigin

/-! # No common root at the rescaled origin -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact
open Polynomial
namespace Turning

variable {l c d e k f g r : ℝ}

namespace Zero

variable {A : Type} [CommRing A] [IsDomain A] [CharZero A]

lemma disjoint {l b a x : A}
    (h : (b=0 ∧ a≠0) ∨ (a=0 ∧ b≠0))
    (hp : p l b a x=0) (hq : q l b 0 0 x=0) : False := by
  have hh : -84*l*x^2+9*b = 0 := by
    simp only [q,mul_zero,zero_mul,add_zero] at hq
    exact eq_zero_of_pow_eq_zero
      ((mul_eq_zero.mp hq).resolve_left (by norm_num))
  have hw : 48*b*x+189*a=0 := by
    unfold p at hp
    apply mul_left_cancel₀ (show (3:A)≠0 by norm_num)
    linear_combination 3*hp+4*x*hh
  rcases h with ⟨rfl,ha⟩|⟨rfl,hb⟩
  · simp [ha] at hw
  have hx : x=0 := by
    simpa [hb] using hw
  simp [hx,hb] at hh

lemma prime (l : ℝ) {b a : ℝ} (h : (b=0 ∧ a≠0) ∨ (a=0 ∧ b≠0)) :
    IsCoprime (p (C l) (C b) (C a) X) (q (C l) (C b) 0 0 X) := by
  rw [isCoprime_iff_aeval_ne_zero]
  intro A _ _ _ x
  let : CharZero A := Algebra.charZero_of_charZero ℝ A
  have he (y : ℝ) := map_ne_zero_iff (algebraMap ℝ A) (algebraMap ℝ A).injective (x:=y)
  have hs : (algebraMap ℝ A b=0 ∧ algebraMap ℝ A a≠0) ∨
      (algebraMap ℝ A a=0 ∧ algebraMap ℝ A b≠0) := by
    simpa only [he,map_eq_zero_iff _ (algebraMap ℝ A).injective] using h
  apply or_iff_not_imp_left.mpr
  intro hp hq
  have hp := not_not.mp hp
  apply disjoint (l:=algebraMap ℝ A l) (x:=x) hs
  · simpa only [p,map_mul,map_add,map_pow,map_ofNat,aeval_C,aeval_X] using hp
  simpa only [q,map_mul,map_neg,map_add,map_pow,map_sub,map_zero,map_ofNat,aeval_C,aeval_X] using hq

lemma degree_p (hl : l≠0) (b a : ℝ) :
    (p (C l) (C b) (C a) X).natDegree=3 := by
  unfold p
  compute_degree!

lemma degree_q (hl : l≠0) (b w u : ℝ) :
    (q (C l) (C b) (C w) (C u) X).natDegree=6 := by
  unfold q
  compute_degree!

end Zero

end Turning
end ThreeBody.Space.Tidal.LongRange.Impact
