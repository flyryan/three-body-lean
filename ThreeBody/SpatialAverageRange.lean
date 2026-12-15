module

public import ThreeBody.SpatialAverageSeventh

/-! # A quantitative family indexed by the initial pair separation -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Average
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open Shooting.Inclined (Approach spatial_approach)
variable {D : Set ℝ} {Q V : Triple3} {f : ℝ → Triple3} {h : ℝ}
open Flyout (innerMass outerMass inner_pos outer_pos)
open Shooting.Inclined (Layout Shot total)
open BoundedPair (binding binding_pos)
open Shooting.Tilt (axis axis_norm)
variable {A : Layout M} {H W d : E} {j l θ p : ℝ} {ξ : ℂ}
open Shooting.Inclined (volume pole)
open Shooting (planar)

/-- A two-sided estimate for the constant b in physical time in terms
of the prescribed initial pair gap a. -/
structure RangeLaw (M : Masses) (e h : ℝ) (Q V : Triple3) (D : Set ℝ) (f : ℝ → Triple3)
    (a b : ℝ) : Prop extends Exact M e h Q V D f where
  gap : ‖pair Q‖ = a
  positive : 0 < b
  size : massFactor M * a^7 / 2000 ≤ b ∧ b ≤ massFactor M * a^7 / 12
  recurrent : (Average.minima f).NeBot
  closest : Tendsto (fun t => t^4 * lengthAt f t) (Average.minima f) (𝓝 b)
  lower : liminf (fun t => t^4 * lengthAt f t) atTop = b

theorem range_law (g : Shot A p H ξ D f)
    (he : M.energyOf A.points (A.launch p H ξ) = e) (hh : h ≤ A.d)
    (hs : |e| ≤ A.budget/4) :
    ∃ b, RangeLaw M e h A.points (A.launch p H ξ) D f A.a b := by
  obtain ⟨l,θ,W,d,_,_,_,hl,hw,hd,hW,hb,⟨ht,hc⟩,_,_,hx,_⟩ := g.comparison
  rw [he] at hb
  have hz := bounds g he hs hW hl hw hd hb ht hc
  have hp := mul_pos (massFactor_pos M) (pow_pos A.ha 7)
  have hs' := sharp (Ejection.journey g.run) g.outcome g.zero hw hW hl hx
  exact ⟨_,exact_of_approach (g.approach he hh),A.inner_radius,
    lt_of_lt_of_le (by positivity) hz.1,hz,hs'.recurrent,hs'.closest,hs'.lower⟩

lemma suitable (A : Layout M) (hs : 4 * |e| * A.a ≤ binding M) :
    |e| ≤ A.budget/4 ∧ -(A.budget/2) ≤ e := by
  have hh : 4*|e| ≤ A.budget := (le_div_iff₀ A.ha).mpr hs
  constructor <;> linarith only [hh,A.surplus,neg_abs_le e]

lemma small_spin (A : Layout M) (hj : 0 < j)
    (hr : A.a * (innerMass M^2*gm M) ≤ j^2) :
    innerMass M * A.margin ≤ j/100 := by
  rw [←A.inner] at hr
  apply le_of_sq_le_sq _ (by positivity : 0 ≤ j/100)
  unfold Layout.margin
  linarith only [hr]

end Tidal.Average

end ThreeBody.Space
