module

public import ThreeBody.SpatialBurrauFinalEllipse

/-! # A clock for the heavy pair from its instantaneous binding energy -/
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

namespace Anomaly
variable {u v : ℝ → E} {N : E}

/-- Square root of minus twice the specific energy of the pair. -/
def scale (x y : E) := √(18/‖x‖-‖y‖^2)

/-- The instantaneous mean motion. -/
def freq (x y : E) := scale x y ^ 3 / 9

/-- The difference between eccentric and mean anomaly. -/
def offset (x y : E) := scale x y*⟪x,y⟫/9

/-- Harmonic coordinates that also make sense for a circular orbit. -/
def cosPart (x y : E) := (1/‖x‖) • x - (⟪x,y⟫/9) • y
def sinPart (x y : E) := (scale x y*‖x‖/9) • y

structure Bound (x y : E) : Prop where
  lower : 1/648 < ‖x‖
  upper : ‖x‖ < 2
  energy : 61/5 ≤ 18/‖x‖-‖y‖^2
  rotation : 1/6 ≤ |det x y|

lemma binding_floor (h : ‖pair P‖ ≤ 2) (hd : 30 ≤ ‖away P‖)
    (hz : 3/2 ≤ ‖away Z‖) (he : masses.energyOf P Z ≤ -12) :
    61/5 ≤ 18/‖pair P‖-‖pair Z‖^2 := by
  obtain ⟨a,b⟩ := third P h
  have ha : 12/‖P.2.1-P.1‖ ≤ (12:ℝ)/28 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hb : 15/‖P.2.2-P.1‖ ≤ (15:ℝ)/28 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  rw [Masses.energyOf,Masses.binding] at he
  change masses.spread Z / 2 - (1*3*4/‖P.2.1-P.1‖ + 1*4*5/‖pair P‖ +
    1*3*5/‖P.2.2-P.1‖) ≤ -12 at he
  rw [relative_energy] at he
  rw [show 18/‖pair P‖ = 9/10*(20/‖pair P‖) by ring]
  linarith only [he,ha,hb,pow_le_pow_left₀ (by norm_num) hz 2]

lemma bound (h : Stretch f T t) : Bound (pair (f t)) (pair (deriv f t)) := by
  obtain ⟨U,hu,_,hv⟩ := forward_unit h.initial
  have hz := (h.push hu hv).trans ((le_abs_self _).trans (projected hu _))
  have ht := right_mem_Icc.mpr h.time
  exact ⟨h.inside.1,h.inside.2,binding_floor h.inside.2.le
    (by linarith only [(h.region t ht).distance,h.time]) hz (h.conserved _ ht),h.rotation⟩

lemma Bound.pos (h : Bound x y) : 0 < ‖x‖ := by linarith only [h.lower]

lemma Bound.sq (h : Bound x y) :
    scale x y ^ 2 = 18/‖x‖-‖y‖^2 :=
  Real.sq_sqrt (by linarith only [h.energy])

lemma Bound.scale_lower (h : Bound x y) : 69/20 ≤ scale x y := by
  have hp : 0 ≤ scale x y := Real.sqrt_nonneg _
  nlinarith only [hp,h.sq,h.energy]

lemma Bound.scale_pos (h : Bound x y) : 0 < scale x y :=
  lt_of_lt_of_le (by norm_num) h.scale_lower

lemma Bound.frequency (h : Bound x y) : 9/2 ≤ freq x y := by
  unfold freq
  linarith only [pow_le_pow_left₀ (by norm_num) h.scale_lower 3]

end Anomaly

end Burrau

end ThreeBody.Space
