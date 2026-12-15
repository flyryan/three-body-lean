module

public import ThreeBody.SpaceFlyoutPeriCounts

/-! # A kernel-checked interval in both speed and transverse launch velocity -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Depth
open Slow
open Search (noise)
open BoundedPair (lengthAt)
open Tilt (mass initial)
open Tilt.Kick (candidate error)
variable {D : Set ℝ} {f : ℝ → Triple3} {p k t : ℝ}

lemma rectangle_target (hp : 1 ≤ p) (hu : p ≤ 25001/25000) :
    -(18040031/10000000000000) ≤ (Slow.Curve.constant hp).tuned ∧
    (Slow.Curve.constant hp).tuned ≤ -(1803131/1000000000000) := by
  let g := Slow.Curve.constant hp
  have he : |g.tuned*p+candidate p| ≤ error p/491000 := Tilt.Kick.estimate g.aims
  have hpos := zero_lt_one.trans_le hp
  have hv : 1 ≤ p^2 := one_le_pow₀ hp
  have hw := pow_le_pow_left₀ hpos.le hu 2
  have h₁ := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 500*1)
    (mul_le_mul_of_nonneg_left hv (by norm_num))
  have h₂ := one_div_le_one_div_of_le (by positivity : 0 < 500*p^2)
    (mul_le_mul_of_nonneg_left hw (by norm_num))
  rw [candidate,error,abs_le] at he
  constructor
  · apply le_of_mul_le_mul_right _ hpos
    change _ ≤ g.tuned*p
    linarith only [hp,he.1,h₁,hw]
  apply le_of_mul_le_mul_right _ hpos
  change g.tuned*p ≤ _
  linarith only [hu,he.2,h₂,hv,hw]

/-- An entire rectangle of initial speeds. No numerical trajectory or
evaluation of the fast polynomial algorithm enters this certificate. -/
theorem rectangle (hp : 1 ≤ p) (hu : p ≤ 25001/25000)
    (hl : -(186317/100000000000) ≤ k) (hk : k ≤ -(186315/100000000000)) :
    Guaranteed p k (noise 25:ℝ) := by
  obtain ⟨ha,hb⟩ := rectangle_target hp hu
  have h : Window (Slow.Curve.constant hp) (noise 25:ℝ) k := by
    refine ⟨Search.noise_pos _,by norm_num [noise],?_⟩
    norm_num [noise,abs_le]
    constructor <;> linarith only [ha,hb,hl,hk]
  exact h.guarantee

lemma rectangle_cutoff : cutoff 25 = 1015279 := by
  rw [cutoff]
  exact le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num)))
    (Nat.le_sqrt.mpr (by norm_num))

theorem rectangle_after (hp : 1 ≤ p) (hu : p ≤ 25001/25000)
    (hl : -(186317/100000000000) ≤ k) (hk : k ≤ -(186315/100000000000))
    (run : MaximalFlight mass initial (Tilt.velocity p k) D f)
    (ht : 6091674 < t) (hm : IsLocalMin (lengthAt f) t) :
    24/25 / 2^50 < lengthAt f t ∧ lengthAt f t < 26/25 / 2^50 := by
  have h := ((rectangle hp hu hl hk).applies D f run).after
    (by rw [rectangle_cutoff];norm_num;exact ht) hm
  norm_num [noise] at h ⊢
  exact h

end Tidal.Shooting.Depth

end ThreeBody.Space
