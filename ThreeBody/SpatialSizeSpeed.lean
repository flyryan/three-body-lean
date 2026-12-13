module

public import ThreeBody.SpatialRadialWeight

/-! # The radial speed and kinetic energy outside the radial motion -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

open Steps
variable {δ ε : ℝ} {B A : Sphere} {m bits k₀ : ℕ} {l r' : ℚ} {back : Bool}

variable {X : Triple3} {i : Choices} {P : Plan} {D : Set ℝ} {f : ℝ → Triple3}

namespace RadialTime

variable {I K v ell y₀ : ℝ}

/-- Change in the square root of the moment of inertia per unit of physical time. -/
def speed (I r : ℝ) := r / √I

def excess (I r K : ℝ) := K - (speed I r)^2

lemma excess_nonneg (H : Run M e z) (ht : 0 ≤ t) (hc : Clear z t) :
    0 ≤ excess (inertia M (z t)) (radial (z t)) (M.spread (vel M (z t))) := by
  have hi := inertia_pos H t
  have hn : 0 ≤ spinFloor (z 0) 0 0 := by unfold spinFloor reserve; positivity
  unfold excess speed
  rw [sub_nonneg,div_pow,Real.sq_sqrt hi.le,div_le_iff₀ hi]
  linarith only [gap H ht hc 0 0, hn]

lemma size_rate (H : Run M e z) (hc : Clear z t) :
    HasDerivAt (fun s => √(inertia M (z s)))
      (speed (inertia M (z t)) (radial (z t)) * tick M e (z t)) t := by
  have hi := inertia_pos H t
  convert! (H.inertia_rate hc).sqrt hi.ne' using 1
  unfold speed
  field_simp

lemma speed_rate (H : Run M e z) (hc : Clear z t) :
    HasDerivAt (fun s => speed (inertia M (z s)) (radial (z s)))
      (((M.spread (vel M (z t))/2 + e - (speed (inertia M (z t)) (radial (z t)))^2) /
        √(inertia M (z t))) * tick M e (z t)) t := by
  have hi := Real.sqrt_pos.mpr (inertia_pos H t)
  convert! (radial_rate H hc).div (size_rate H hc) hi.ne' using 1
  unfold speed
  field_simp

lemma speed_cont (H : Run M e z) :
    Continuous (fun t => speed (inertia M (z t)) (radial (z t))) :=
  (radial_continuous.comp H.full.cont).div ((inertia_cont M).comp H.full.cont).sqrt
    (fun t => (Real.sqrt_pos.mpr (inertia_pos H t)).ne')

end RadialTime

end Horizon

end ThreeBody.Space
