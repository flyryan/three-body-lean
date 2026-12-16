module

public import ThreeBody.SpatialAliasDifferent

/-! # One choice of energy and expansion that carries both systems into permanent escape -/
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
open Axial
open Ejection.Line (pt)
namespace Ambiguous
variable {q v l m z i u' : ℝ}

open Endpoint (Border heavy potential pairProduct)
open Detection (rho)
open Ejection (radialSpeed)

def bill (M : Masses) := 2*Detection.gravity M*potential M (radius M) (radius M/2)/(radius M)^2

def fee (M : Masses) := pairProduct M/(radius M/2)

lemma outside (M : Masses) : heavy M*(radius M/2)<radius M := by
  linarith only [mul_lt_mul_of_pos_right (Fork.margin M) (radius_pos M)]

lemma bill_pos (M : Masses) : 0 < bill M := by
  have hr := radius_pos M
  have hv := Endpoint.positive (by positivity) (outside M)
  have hg := Detection.positive_gravity M
  unfold bill
  positivity

lemma fee_pos (M : Masses) : 0 < fee M := by
  exact div_pos (Endpoint.pair_pos M) (_root_.half_pos (radius_pos M))

structure Pay (M : Masses) (a e : ℝ) : Prop where
  out : 0 < a
  fast : bill M < a^2
  binding : e+fee M < 0

lemma joint (M N : Masses) : ∃ a e, Pay M a e ∧ Pay N a e := by
  have hp := bill_pos M
  have hq := bill_pos N
  refine ⟨√(bill M+bill N),-(fee M+fee N),?_⟩
  have hv := Real.sqrt_pos.mpr (add_pos hp hq)
  have hs := Real.sq_sqrt (add_pos hp hq).le
  have hf := fee_pos M
  have hg := fee_pos N
  constructor <;> exact ⟨hv,by linarith only [hs,hp,hq],by linarith only [hf,hg]⟩

lemma Pay.barrier (hp : Pay M a e) (j : Sight M e D f t d) (hx : jacobi M f t=point M)
    (hy : deriv (jacobi M f) t=a • point M) :
    Border M e (radius M/2) f t := by
  have hR := radius_pos M
  have hr : rho M f t=radius M := by
    change ‖jacobi M f t‖=radius M
    rw [hx,distance]
  have hv : radialSpeed M f t=a*radius M := by
    rw [radialSpeed,hx,hy,Burrau.Early.outward,real_inner_smul_right,
      real_inner_self_eq_norm_sq,distance]
    field_simp
  have hs : 0 < Endpoint.score M (radius M/2) f t := by
    rw [Endpoint.score,hr,hv,Endpoint.spare,mul_pow]
    exact sub_pos.mpr ((div_lt_iff₀ (sq_pos_of_pos hR)).mp hp.fast)
  constructor
  · exact (show lengthAt f t < radius M/2 by rw [j.zero];exact _root_.half_pos hR)
  · rw [hr]
    exact outside M
  · rw [hv]
    exact mul_pos hp.out hR
  · exact hs.le
  exact le_trans hp.binding.le (_root_.half_pos (mul_pos (outer_pos M) hs)).le

end Ambiguous

end ThreeBody.Space.Tidal.LongRange.Impact
