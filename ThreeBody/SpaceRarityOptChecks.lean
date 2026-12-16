module

public import ThreeBody.SpaceRarityOptRational

/-! # Exact inequalities sufficient to enclose the global optimizer -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Opt
open Rarity.Arc

/-- Rational tests of the support and its two linear coefficients.  The
weight m combines the equation and the inequality into one majorant. -/
def Checks {S : Type} [Field S] [LT S] (A B C : Jet S) (m : S) : Prop :=
  let f : S := 2268*2268
  let g : S := 11616*7082460*f
  0<A.val ∧ 0<B.val+C.val ∧ 0<B.val-C.val ∧
  A.val/f + m*(B.val/g) < 20/10^140 ∧
  (A.dx/f + m*(B.dx/g))^2 < 1/10^150 ∧
  (A.dy/f + m*(B.dy/g))^2 < 1/10^150

def checked (r w t d m : ℝ) : Prop :=
  Checks (Jet.real r w t d eqn) (Jet.real r w t d env) (Jet.real r w t d change) m

lemma from_rat {r w t d m : ℚ}
    (h : Checks (Jet.rational r w t d eqn) (Jet.rational r w t d env)
      (Jet.rational r w t d change) m) : checked r w t d m := by
  unfold checked
  rw [←Jet.lift_real,←Jet.lift_real,←Jet.lift_real]
  simp only [Checks,Jet.lift] at h ⊢
  obtain ⟨a,b,c,f,g,i⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa only [Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat,Rat.cast_sub,Rat.cast_add,
      Rat.cast_mul,Rat.cast_div,Rat.cast_pow] using (Rat.cast_lt (K:=ℝ)).mpr a
  · simpa only [Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat,Rat.cast_sub,Rat.cast_add,
      Rat.cast_mul,Rat.cast_div,Rat.cast_pow] using (Rat.cast_lt (K:=ℝ)).mpr b
  · simpa only [Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat,Rat.cast_sub,Rat.cast_add,
      Rat.cast_mul,Rat.cast_div,Rat.cast_pow] using (Rat.cast_lt (K:=ℝ)).mpr c
  · simpa only [Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat,Rat.cast_sub,Rat.cast_add,
      Rat.cast_mul,Rat.cast_div,Rat.cast_pow] using (Rat.cast_lt (K:=ℝ)).mpr f
  · simpa only [Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat,Rat.cast_sub,Rat.cast_add,
      Rat.cast_mul,Rat.cast_div,Rat.cast_pow] using (Rat.cast_lt (K:=ℝ)).mpr g
  · simpa only [Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat,Rat.cast_sub,Rat.cast_add,
      Rat.cast_mul,Rat.cast_div,Rat.cast_pow] using (Rat.cast_lt (K:=ℝ)).mpr i

end Opt

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
