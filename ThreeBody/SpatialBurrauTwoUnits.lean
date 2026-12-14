module

public import ThreeBody.SpatialBurrauShortSweep

/-! # Two-sided approximation of the limiting ellipse in every two-unit window -/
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

/-- A two-sided bound between the entire ellipse and a two-unit section
of the actual path in ordinary physical time. -/
def ShortWindow (f : ℝ → Triple3) (A B : E) (s r : ℝ) : Prop :=
  (∀ t ∈ Icc s (s+2), ∃ L ∈ locus A B, ‖L-pair (f t)‖ ≤ r) ∧
  (∀ L ∈ locus A B, ∃ t ∈ Icc s (s+2), ‖L-pair (f t)‖ ≤ r)

theorem Launch.two_units (h : Launch f D T) (H : MaximalFlight masses Q V D f)
    (he : Follows f T A B) (hs : T ≤ s) :
    ShortWindow f A B s (194400/(28+(s-T))^2) := by
  refine ⟨fun t ht => he.windows s hs |>.1 t ⟨ht.1,by linarith only [ht.2]⟩,?_⟩
  intro L hl
  obtain ⟨t,ht,hd,hp⟩ := h.short_sweep H hs (he.orbit.horiz_pos hl)
  have hw := h.uniform H he.angular he.shape hs ht.1
  rw [he.orbit.hit hl hd hp] at hw
  exact ⟨t,ht,hw⟩

/-- The original at-rest data and the corresponding spatial perturbations. -/
theorem ReachesBox.two_units {ε : ℚ} (h : ReachesBox ε) (hp : Nearby (ε:ℝ) Q V) :
    ∃! f, Permanent Q V f ∧ ∃ A B, Follows f 72 A B ∧
      ∀ s ≥ 72, ShortWindow f A B s (194400/(28+(s-72))^2) := by
  obtain ⟨f,⟨hf,A,B,he⟩,hu⟩ := h.ellipse hp
  obtain ⟨H,hl⟩ := Reaches.launched (h.specialize hp) (h.specialize hp.neg) hp.ordinary hp.energy hf
  exact ⟨f,⟨hf,A,B,he,fun _ hs => hl.two_units H he hs⟩,
    fun g hg => hu g ⟨hg.1,let ⟨a,b,hb,_⟩ := hg.2; ⟨a,b,hb⟩⟩⟩

end Burrau

end ThreeBody.Space
