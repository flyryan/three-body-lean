module

public import ThreeBody.SpaceFlyoutPreciseVerify

/-! # Direct rational calculations with a certified interval reader -/
@[expose] public section
open ThreeBody.Space ThreeBody.Space.Tidal.Shooting.Wave
open Sparse Numerical ThreeBody.Space.Tidal.Shooting.Reduce
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
namespace ThreeBody.Space.Tidal.Shooting.Reduce.Seven

open Slow Enclosures

open _root_.ThreeBody.Space.Tidal.Shooting.Precise.Lookup

def check (X Δ l r : ℚ) (is : List ℕ) : Bool :=
  match lookup X Δ with
  | some u => decide (l < u.lo ∧ u.hi < r ∧ u.passes = is)
  | none => false

theorem central :
    check (-(18031521/10^13)) 0 (58/10^30) (73/10^30) [19639] = true := by
  decide +kernel

theorem error_radius :
    check (-(18031521/10^13)) (1/10^16) (57/10^30) (74/10^30) [19639] = true := by
  decide +kernel

theorem lower_endpoint :
    check (-(18031526/10^13)) 0 (15/10^31) (47/10^31) [19650] = true := by
  decide +kernel

theorem upper_endpoint :
    check (-(18031516/10^13)) 0 (64/10^30) (80/10^30) [19629] = true := by
  decide +kernel

theorem near_switch :
    check (-(1803152107/10^15)) 0 (123/10^30) (145/10^30) [19639,19640] = true := by
  decide +kernel

theorem imprecise :
    check (-(18031521/10^13)) (7/10^15) (16/10^30) (145/10^30) [19639,19640] = true := by
  decide +kernel

theorem crosses_edge :
    lookup (-(18031526/10^13)) (1/10^30) = none := by decide +kernel

theorem invalid_width :
    lookup (-(18031521/10^13)) (-(1/10^50)) = none := by decide +kernel

theorem check_ok {X Δ l r : ℚ} {is : List ℕ} (h : check X Δ l r is = true) :
    ∃ o, lookup X Δ = some o ∧ l < o.lo ∧ o.hi < r ∧ o.passes = is := by
  unfold check at h
  split at h
  · rename_i o he
    exact ⟨o,he,of_decide_eq_true h⟩
  contradiction

end ThreeBody.Space.Tidal.Shooting.Reduce.Seven
