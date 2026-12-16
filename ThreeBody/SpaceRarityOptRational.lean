module

public import ThreeBody.SpaceRarityOptMidpoint

/-! # Exact rational evaluation of the three supporting coefficients -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Opt
open Rarity.Arc

namespace Jet

def lift (j : Jet ℚ) : Jet ℝ :=
  ⟨j.val,j.dr,j.dx,j.dy,j.xx,j.xy,j.yy⟩

lemma lift_real (r w t d : ℚ) (e : Expr) :
    lift (rational r w t d e) = real r w t d e := by
  unfold rational real
  induction e with
  | add _ _ i k | mul _ _ i k | sub _ _ i k =>
    simp only [eval,←i,←k]
    simp [lift,plus,minus,times]
  | neg _ i =>
    simp only [eval,←i]
    simp [lift,neg]
  | _ => simp [lift,eval]
end Jet

end Opt

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
