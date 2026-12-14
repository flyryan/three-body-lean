module

public import ThreeBody.SpatialBurrauShapeErrors

/-! # Uniform approach of every physical displacement to the final ellipse -/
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

lemma Stretch.small_moment (h : Stretch f T t) : ‖hVec f t‖ ≤ 6 := by
  have hs := right_mem_Icc.mpr h.time
  exact (moment_le _ _).trans
    (radius_speed (h.region t hs) (sub_nonneg.mpr h.time) (h.conserved t hs))

/-- Every position of the actual pair from the exit time onward has an
explicit nearby point on the same fixed ellipse. -/
theorem Launch.pointwise (h : Launch f D T) (H : MaximalFlight masses Q V D f)
    (ha : Approaches (hVec f) T A) (hb : Approaches (eVec f) T B) (ht : T ≤ t) :
    point A B (pair (f t)) ∈ locus A B ∧
    ‖point A B (pair (f t))-pair (f t)‖ ≤ 194400/(28+(t-T))^2 := by
  have he := h.elliptic H ha hb
  have hh (t : ℝ) (hs : T ≤ t) := h.continue (h.forever H hs) hs
  have hn : ‖A‖ ≤ 6 := by
    apply le_of_tendsto ha.1.norm
    filter_upwards [eventually_ge_atTop T] with a hs
    exact (hh a hs).small_moment
  have hz := hh t ht
  have hw := flatten_ne A (cross_xy hz.rotation)
  obtain ⟨hp,hr⟩ := shape_errors (x:=pair (f t)) (y:=pair (deriv f t))
    (by linarith only [hz.inside.1]) hz.inside.2.le hn hz.small_moment
    (ha.2 t ht) (hb.2 t ht)
  refine ⟨he.point_mem hw,(he.distance hw hp hr).trans ?_⟩
  rw [←mul_div_assoc]
  norm_num

lemma Launch.uniform (h : Launch f D T) (H : MaximalFlight masses Q V D f)
    (ha : Approaches (hVec f) T A) (hb : Approaches (eVec f) T B)
    (hs : T ≤ s) (ht : s ≤ t) :
    ‖point A B (pair (f t))-pair (f t)‖ ≤ 194400/(28+(s-T))^2 := by
  apply (h.pointwise H ha hb (hs.trans ht)).2.trans
  exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos (by linarith))
    (pow_le_pow_left₀ (by linarith) (by linarith) _)

end Burrau

end ThreeBody.Space
