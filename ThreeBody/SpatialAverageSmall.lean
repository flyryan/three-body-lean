module

public import ThreeBody.SpatialAverageGaps

/-! # The leading constant has no positive lower bound at fixed energy and angular momentum -/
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

/-- Choose the separation small enough for any three requested
tolerances. The required initial velocity may grow without bound. -/
lemma small_gap (M : Masses) (e : ℝ) (hj : 0 < j) {ε : ℝ} (hε : 0 < ε) :
    ∃ a > 0, 4 * |e| * a ≤ binding M ∧ a * (innerMass M^2*gm M) ≤ j^2 ∧
      massFactor M * a^7 / 12 < ε := by
  have h₁ : ContinuousAt (fun a : ℝ => 4 * |e| * a) 0 := by fun_prop
  have h₂ : ContinuousAt (fun a : ℝ => a * (innerMass M^2*gm M)) 0 := by fun_prop
  have h₃ : ContinuousAt (fun a : ℝ => massFactor M * a^7 / 12) 0 := by fun_prop
  have ha := h₁.eventually (gt_mem_nhds (by simpa using binding_pos M :
    4 * |e| * 0 < binding M))
  have hb := h₂.eventually (gt_mem_nhds (by simpa using sq_pos_of_pos hj :
    0 * (innerMass M^2*gm M) < j^2))
  have hc := h₃.eventually (gt_mem_nhds (by simpa using hε :
    massFactor M * 0^7 / 12 < ε))
  have hd : ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a := self_mem_nhdsWithin
  obtain ⟨a,hp,hs,hr,hu⟩ := (hd.and
    ((ha.and (hb.and hc)).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨a,hp,hs.le,hr.le,hu⟩

theorem arbitrarily_small_plane (M : Masses) (e j h : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q V D f a b, RangeLaw M e h Q V D f a b ∧ 0 < a ∧ b < ε ∧
      total M Q V = j • pole ∧ (∀ t ≥ 0, planar (f t) ∧ planar (deriv f t) ∧
        total M (f t) (deriv f t) = j • pole) := by
  obtain ⟨a,ha,hs,_,hb⟩ := small_gap M e one_pos hε
  obtain ⟨Q,V,D,f,b,g,_,hJ,hp⟩ := planar_gap M e j h ha hs
  exact ⟨Q,V,D,f,a,b,g,ha,g.size.2.trans_lt hb,hJ,hp⟩

theorem arbitrarily_small_spatial (M : Masses) (e h : ℝ) (hj : 0 < j)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Q V f a b, RangeLaw M e h Q V univ f a b ∧ 0 < a ∧ b < ε ∧
      0 < volume M Q V ∧ ‖total M Q V‖ = j := by
  obtain ⟨a,ha,hs,hr,hb⟩ := small_gap M e hj hε
  obtain ⟨Q,V,f,b,g,hv,hJ,_⟩ := spatial_gap M e h hj ha hs hr
  exact ⟨Q,V,f,a,b,g,ha,g.size.2.trans_lt hb,hv,hJ⟩

end Tidal.Average

end ThreeBody.Space
