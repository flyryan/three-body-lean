module

public import ThreeBody.SpatialBurrauRevisited

/-! # The limiting ellipse of the physical motion, including spatial changes of the launch -/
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

variable {A L : E}

/-- Identify the maximal motion used for the derivative estimates with the
unique all-time Newtonian solution from the same data. -/
theorem Reaches.launched (ha : Reaches Q V) (hb : Reaches Q (-V))
    (hq : Sundman.ordinary Q) (he : masses.energyOf Q V ≤ -12)
    (hf : Permanent Q V f) :
    MaximalFlight masses Q V univ f ∧ Launch f univ 72 := by
  obtain ⟨D,F,H⟩ := spatial masses Q V hq
  have hd : D = univ := eq_univ_of_forall fun t => (ha.both hb hq he H t).1
  subst D
  have hm := regular_motion H (fun t => (ha.both hb hq he H t).2.1)
  have hw : F = f := funext fun t =>
    hf.unique isOpen_univ isPreconnected_univ (mem_univ _) hm (mem_univ t)
  subst F
  exact ⟨H,ha.launch he H⟩

theorem Reaches.ellipse (ha : Reaches Q V) (hb : Reaches Q (-V))
    (hq : Sundman.ordinary Q) (he : masses.energyOf Q V ≤ -12) :
    ∃! f, Permanent Q V f ∧ ∃ A B, Follows f 72 A B := by
  obtain ⟨f,hf,hu⟩ := ha.permanent hb hq he
  obtain ⟨H,h⟩ := ha.launched hb hq he hf
  exact ⟨f,⟨hf,h.follows H⟩,fun g hg => hu g hg.1⟩

theorem ReachesBox.ellipse {ε : ℚ} (h : ReachesBox ε) (hp : Nearby (ε:ℝ) Q V) :
    ∃! f, Permanent Q V f ∧ ∃ A B, Follows f 72 A B :=
  Reaches.ellipse (h.specialize hp) (h.specialize hp.neg) hp.ordinary hp.energy

/-- The original triangle and its 18-coordinate neighborhood. -/
theorem ellipse_orbit {gs : List Newton.Panel} (h : Newton.Burrau.test gs = true)
    (hp : Newton.Family.Box9 (1/2^1300) Q initial)
    (hv : Newton.Family.Box9 (1/2^1300) V 0) :
    ∃! f, Permanent Q V f ∧ ∃ A B, Follows f 72 A B := by
  refine ReachesBox.ellipse (test_reaches h) ⟨noise_small,?_,?_⟩
  · simpa only [Newton.Burrau.noise,Rat.cast_div,Rat.cast_one,Rat.cast_pow,
      Rat.cast_ofNat] using hp
  simpa only [Newton.Burrau.noise,Rat.cast_div,Rat.cast_one,Rat.cast_pow,
    Rat.cast_ofNat] using hv

theorem ellipse_rest {gs : List Newton.Panel} (h : Newton.Burrau.test gs = true) :
    ∃! f, Permanent initial 0 f ∧ ∃ A B, Follows f 72 A B :=
  ReachesBox.ellipse (test_reaches h) (Nearby.base (by unfold Newton.Burrau.noise; positivity)
    noise_small)

end Burrau

end ThreeBody.Space
