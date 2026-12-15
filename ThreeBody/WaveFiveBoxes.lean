module

public import ThreeBody.WaveFiveLaunch
public import ThreeBody.SpaceFlyoutReduceHistory

@[expose] public section
open ThreeBody.Space ThreeBody.Space.Tidal.Shooting.Wave
open Sparse Numerical ThreeBody.Space.Tidal.Shooting.Reduce
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

namespace ThreeBody.Space.Tidal.Shooting.Reduce.Five

open Slow Depth Tidal.Shooting.Steps
open _root_.ThreeBody.Space.Tidal.BoundedPair (lengthAt)
open Set
variable {p k t : ℝ} {D : Set ℝ} {f : ℝ → Triple3} {τ : ℕ → ℝ}
  {leftSide : Prop}

theorem range_nearby (hp : 1 ≤ p) (hu : p ≤ 1+3/10^10) :
    -(18036201/10^13) - 3/10^10/480 < (Curve.constant hp).tuned ∧
    (Curve.constant hp).tuned < -(18036154/10^13) + 3/10^10/480 := by
  let g := Curve.constant (p:=1) le_rfl
  obtain ⟨ha,hb⟩ := threshold g.aims
  have hc := speed_control (Curve.constant hp).aims g.aims
  rw [abs_of_nonneg (sub_nonneg.mpr hp),abs_le] at hc
  constructor <;> linarith only [ha,hb,hc.1,hc.2,hu]

theorem left_box (hp : 1 ≤ p) (hu : p ≤ 1+3/10^10)
    (hl : -(1804084/10^12) ≤ k) (hk : k ≤ -(1804083/10^12)) :
    Certified (Curve.constant hp) (1/2^32) k True := by
  obtain ⟨ha,hb⟩ := range_nearby hp hu
  apply first
  refine ⟨by norm_num,by norm_num,?_⟩
  rw [abs_le]
  constructor <;> linarith only [ha,hb,hl,hk]

theorem right_box (hp : 1 ≤ p) (hu : p ≤ 1+3/10^10)
    (hl : -(18031526/10^13) ≤ k) (hk : k ≤ -(18031516/10^13)) :
    Certified (Curve.constant hp) (1/2^32) k False := by
  obtain ⟨ha,hb⟩ := range_nearby hp hu
  apply second
  refine ⟨by norm_num,by norm_num,?_⟩
  rw [abs_le]
  constructor <;> linarith only [ha,hb,hl,hk]

theorem later_minima {hp : 1 ≤ p} (h : History (Curve.constant hp) (1/2^32) k leftSide D f τ)
    (ht : 68919444 < t) (hs : IsLocalMin (lengthAt f) t) :
    24/25 / 2^64 < lengthAt f t ∧ lengthAt f t < 26/25 / 2^64 := by
  have hj := h.after (n:=11486574) (by norm_num) (by norm_num) (by norm_num;exact ht) hs
  norm_num at hj ⊢
  exact hj

theorem any_closest {hp : 1 ≤ p} (h : History (Curve.constant hp) (1/2^32) k leftSide D f τ)
    (ht : Hit f t) : t ≤ 3071118 := by
  have hi := h.time_bound 511852 (by norm_num) t ht
  norm_num at hi
  exact hi

end ThreeBody.Space.Tidal.Shooting.Reduce.Five
