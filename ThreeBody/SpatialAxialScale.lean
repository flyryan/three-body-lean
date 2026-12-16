module

public import ThreeBody.SpatialImprintFull

/-! # Mass and direction variables for the eighth measurement -/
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

namespace Axial

/-- Symmetric mass fraction of the colliding pair. -/
def share (M : Masses) := left M*right M

/-- The factor that multiplies the signed mass asymmetry. -/
def weight (M : Masses) := ratioOf M*share M

def imbalance (M : Masses) := left M-right M

lemma share_pos (M : Masses) : 0 < share M :=
  mul_pos (div_pos M.h₂ (add_pos M.h₂ M.h₃)) (div_pos M.h₃ (add_pos M.h₂ M.h₃))

lemma weight_pos (M : Masses) : 0 < weight M := mul_pos (ratio_pos M) (share_pos M)

lemma imbalance_sq (M : Masses) : imbalance M^2 = 1-4*share M := by
  rw [imbalance,share]
  nlinarith only [congrArg (fun z : ℝ => z^2) (Flyout.split M)]

lemma invariant (M : Masses) :
    share M^3 * cap (ratioOf M) = (9/2)*signature M/marker M := by
  have hb := add_pos M.h₂ M.h₃
  rw [eq_div_iff (Inertia.marker_pos M).ne',mul_assoc,mul_comm (cap _),cap_ratio,
    sig_eq,share,left,right]
  field_simp

lemma size_code (M : Masses) :
    weight M^3*(1+ratioOf M) = ((9/2)*signature M/marker M)*ratioOf M := by
  rw [←invariant,cap,weight]
  ring

lemma small_pair (h : ratioOf N < ratioOf M) (hs : signature M=signature N)
    (hc : marker M=marker N) : imbalance N^2 < imbalance M^2 := by
  have hp := invariant M
  rw [hs,hc,←invariant N] at hp
  rw [imbalance_sq,imbalance_sq]
  have hm : share M < share N := by
    by_contra! hn
    have hx := cap_mono (ratio_pos N) h
    have hy : 0 < cap (ratioOf N) := by
      have := ratio_pos N
      unfold cap
      positivity
    have hz := mul_lt_mul_of_pos_left hx (pow_pos (share_pos M) 3)
    exact (hz.trans_le hp.le).not_ge
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (share_pos N).le hn 3) hy.le)
  linarith

lemma passage (hs : signature M=signature N) (hc : marker M=marker N) :
    ratioOf M*(1-(weight N/weight M)^3) = (ratioOf M-ratioOf N)/(1+ratioOf N) := by
  have hp := weight_pos M
  have hq := ratio_pos N
  have ha := size_code M
  rw [hs,hc] at ha
  have hb := size_code N
  rw [div_pow]
  field_simp
  linear_combination ratioOf N*ha - ratioOf M*hb

end Axial

end ThreeBody.Space.Tidal.LongRange.Impact
