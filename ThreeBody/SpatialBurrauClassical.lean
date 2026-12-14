module

public import ThreeBody.SpatialBurrauOrdinary

/-! # A global classical solution from the exact initial triangle -/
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

variable {gs : List Newton.Panel}

/-- No definitions from collision regularization occur in the conclusion.
The comparison clause only asks the other curve to satisfy Newton's
equations on its own open interval about the starting time. -/
theorem classical_orbit (ha : Newton.Burrau.test gs = true) :
    ∃ F : ℝ → Triple3, F 0 = Seven.initial ∧ deriv F 0 = 0 ∧
      (∀ t, HasDerivAt F (deriv F t) t ∧
        HasDerivAt (deriv F) (Seven.masses.accel (F t)) t) ∧
      (∀ t : ℝ, 1/2500 ≤ ‖(F t).2.1-(F t).1‖ ∧ 1/2500 ≤ ‖(F t).2.2-(F t).2.1‖ ∧
        1/2500 ≤ ‖(F t).2.2-(F t).1‖) ∧
      (∃ K : ℝ, ∀ t : ℝ, ‖(F t).2.2-(F t).2.1‖ ≤ K) ∧
      Tendsto (fun t => ‖(F t).1-(1/9:ℝ) • ((4:ℝ) • (F t).2.1+(5:ℝ) • (F t).2.2)‖)
        atTop atTop ∧
      (∀ t : ℝ, 72 ≤ |t| → 1/648 < ‖pair (F t)‖ ∧ ‖pair (F t)‖ < 2 ∧
        32+3/2*(|t|-72) ≤ ‖away (F t)‖) ∧
      ∀ (D : Set ℝ) (G : ℝ → Triple3), IsOpen D → IsPreconnected D → 0 ∈ D →
        Solves D G → EqOn G F D := by
  obtain ⟨F,⟨H,hc,hl,hb,ht⟩,_⟩ := pythagorean ha
  have hh := smooth H hc
  refine ⟨F,hh.1,hh.2.1,fun t => hh.2.2 t (mem_univ _),hc,hb,hl,?_,
    fun _ _ ho hp hz hg => hh.agree hc ho hp hz hg⟩
  intro t h
  have ej := from_rest H ha
  have hi := (ej.both H Horizon.ordinary_seven t).2.2
  have hx := ej.prefixBound 72 (by norm_num)
  have hv : MaximalFlight masses initial (Seven.velocities 0) univ F := by rwa [at_rest]
  have hw := to_departure (Newton.Burrau.certified hv ha).2
  have he : Launch F univ 72 :=
    ⟨⟨_,by rw [energy]; norm_num,H.flight⟩,hx.1,hx.2.ordinary (by norm_num),hw⟩
  refine ⟨?_,ht _ h⟩
  rw [hi]
  exact (he.continue (mem_univ _) h).inside.1

end Burrau

end ThreeBody.Space
