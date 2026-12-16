module

public import ThreeBody.SpatialRayCollinear

/-! # Two binary approaches in the escape and recurrence class -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A B w : E} {e h ι : ℝ}
open Flyout (left right innerMass)
open BoundedPair (binding)
open Burrau (pair)
open Ejection.Line (pt)

namespace Fork

open Endpoint (Border heavy potential pairProduct)
open Detection (rho)
open Ejection (radialSpeed)
open Ejection.Line (Inline)

def level (M : Masses) := -2 * pairProduct M

def rate (M : Masses) := √(2*Detection.gravity M*potential M 1 (1/2)+1)

lemma margin (M : Masses) : heavy M*(1/2)<1 := by
  linarith only [Endpoint.weights M,Endpoint.light_pos M]

lemma radicand (M : Masses) : 0 < 2*Detection.gravity M*potential M 1 (1/2)+1 := by
  have hv := Endpoint.positive (by norm_num) (margin M)
  have hg := Detection.positive_gravity M
  positivity

lemma barrier (j : Sight M (level M) D f t d) (hx : jacobi M f t=pt 1)
    (hy : deriv (jacobi M f) t=rate M • pt 1) :
    Border M (level M) (1/2) f t := by
  have hr : rho M f t=1 := by
    change ‖jacobi M f t‖=1
    rw [hx]
    norm_num
  have hv : radialSpeed M f t=rate M := by
    rw [radialSpeed,hx,hy,Burrau.Early.outward,real_inner_smul_right,real_inner_self_eq_norm_sq]
    norm_num
  have hs : Endpoint.score M (1/2) f t=1 := by
    rw [Endpoint.score,hr,hv,Endpoint.spare,rate,Real.sq_sqrt (radicand M).le]
    ring
  constructor
  · exact (show lengthAt f t < 1/2 by rw [j.zero];norm_num)
  · rw [hr]
    exact margin M
  · rw [hv]
    exact Real.sqrt_pos.mpr (radicand M)
  · rw [hs]
    norm_num
  rw [hs,level]
  linarith only [outer_pos M]

lemma event_at_border (H : MaximalFlight M P V D f)
    (hp : Inline P) (hv : Inline V) (j : Sight M (M.energyOf P V) D f t d)
    (hi : Border M (M.energyOf P V) (1/2) f t) (ha : Axial.Allowed M) :
    AxialEvent M P V D f t d := by
  have he := contact_budget j.toSite hi.band (by
    linarith only [hi.binding,Endpoint.pair_pos M])
  have hl : 0 < dilationAt M f t := by
    rw [j.dilation]
    exact mul_pos (mul_pos (outer_pos M) hi.out) j.radius_pos
  rw [dilationAt] at hl
  refine ⟨j,axis_tide j H hp hv,by linarith only [hl],ha,Or.inl (Or.inl ?_)⟩
  have hn : 0 < inertiaAt M f t := j.law.apart
  rw [inline_zero M hp hv,zero_add]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by norm_num) he) hn) (by norm_num)

end Fork

end ThreeBody.Space.Tidal.LongRange.Impact
