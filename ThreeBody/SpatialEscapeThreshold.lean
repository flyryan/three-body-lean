module

public import ThreeBody.SpatialEscapeExit

/-! # An energy threshold for choosing the inner length bound -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Endpoint
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R α β l m h γ : ℝ} {n i : ℕ}

open Flyout (left right left_pos right_pos outerMass outer_pos)
open Detection (rho innerRadius outerRadius positive_gravity)
open Ejection (separation radialSpeed radialAccel jacobi force Journey)

def scale (M : Masses) := outerMass M * Detection.gravity M

lemma scale_pos (M : Masses) : 0 < scale M := mul_pos (outer_pos M) (positive_gravity M)

/-- In units of energy, the two speed tests amount to a single upper
envelope. Its active branch changes when e + Gbc/L crosses zero. -/
def threshold (M : Masses) (e R L : ℝ) :=
  scale M * potential M R L + max 0 (e + pairProduct M / L)

def cost (M : Masses) (R L : ℝ) := scale M * potential M R L + pairProduct M / L

theorem test_iff :
    Test M e L r R u ↔ r < L ∧ heavy M*L < R ∧ 0 < u ∧
      threshold M e R L < outerMass M*u^2/2 := by
  rw [threshold,←lt_sub_iff_add_lt',max_lt_iff]
  have he : outerMass M*u^2/2-scale M * potential M R L = outerMass M*spare M L R u/2 := by
    unfold scale spare
    ring
  rw [he,div_pos_iff_of_pos_right two_pos,mul_pos_iff_of_pos_left (outer_pos M)]
  exact ⟨fun i => ⟨i.inside,i.outside,i.out,i.fast,i.binding⟩,
    fun ⟨hi,ho,hv,hf,hb⟩ => ⟨hi,ho,hv,hf,hb⟩⟩

lemma threshold_lower (M : Masses) (e R L : ℝ) :
    scale M*potential M R L ≤ threshold M e R L ∧
    cost M R L+e ≤ threshold M e R L := by
  unfold threshold cost
  constructor
  · exact le_add_of_nonneg_right (le_max_left _ _)
  linarith only [le_max_right 0 (e+pairProduct M/L)]

lemma threshold_cost (he : 0 ≤ e + pairProduct M/L) :
    threshold M e R L = cost M R L + e := by
  rw [threshold,max_eq_right he,cost]
  ring

lemma threshold_work (he : e + pairProduct M/L ≤ 0) :
    threshold M e R L = scale M * potential M R L := by
  rw [threshold,max_eq_left he,add_zero]

lemma cheaper (hi : 0 ≤ l) (hh : l ≤ L) (hn : heavy M*L < R) :
    scale M*potential M R l ≤ scale M*potential M R L :=
  mul_le_mul_of_nonneg_left (reaches (light_pos M) (heavy_pos M) hi hh hn).1 (scale_pos M).le

def marginal (M : Masses) (R L : ℝ) :=
  scale M*L^2*stretch (light M) (heavy M) R L

lemma cost_rate (hi : 0 < L) (hn : heavy M*L < R) :
    HasDerivAt (cost M R) ((marginal M R L-pairProduct M)/L^2) L := by
  obtain ⟨h₁,h₂,_⟩ := point_pos (light_pos M) (heavy_pos M) hi.le hn
  convert! ((work_stretch h₁ h₂).const_mul (scale M)).add
    ((hasDerivAt_const L (pairProduct M)).div (hasDerivAt_id' L) hi.ne') using 1
  unfold marginal
  field_simp
  ring

end Tidal.Endpoint

end ThreeBody.Space
