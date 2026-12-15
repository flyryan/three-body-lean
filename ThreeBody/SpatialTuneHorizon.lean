module

public import ThreeBody.SpatialTuneDecision

/-! # A collision deadline and arbitrarily late collisions near the tuned launch -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Shooting.Slow
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt clearance Floor)
open RadialPhase (Leg Frequency Clock lenz pairing instant)
open Tilt (mass initial axis base normal)
variable {D D' : Set ℝ} {Q V P Z : Triple3} {f g : ℝ → Triple3}
  {x y w W U A B C : E} {L v l h θ : ℝ} {p q : ℝ}

namespace Curve
variable {φ : ℝ → ℝ} (H : Curve φ) {n m : ℕ}
include H

/-- A single launch inequality rules out every collision from a given
time onward, with no integration of the trajectory. It uses the exact
tuned value or a lower bound on the launch difference. -/
theorem horizon (hk : |k| ≤ 1/100)
    (g : MaximalFlight mass initial (Tilt.velocity (φ k) k) D f)
    (ht : 0 ≤ t) (hs : ¬ Sundman.ordinary (f t)) :
    H.tuned < k ∧ k < 0 ∧ (k-H.tuned)*φ k*(498+9/10*φ k*t)^2 ≤ 9/2 := by
  have R : Trial (φ k) k D f := ⟨g,H.fast k,hk⟩
  obtain ⟨α,hα⟩ := R.exists_ray
  let F : Sweep (φ k) k := ⟨D,f,α,R,hα⟩
  obtain ⟨hk₀,hk₁,_⟩ := H.deadline (H.catalog F) ht hs
  refine ⟨hk₀,hk₁,?_⟩
  have hr : lengthAt f t = 0 :=
    le_antisymm (not_lt.mp fun h => hs ((F.regular ht).mpr h)) (norm_nonneg _)
  have he := R.uncertainty ht
  rw [signed,BoundedPair.turn_zero hr,PiLp.zero_apply,sub_zero] at he
  have hh := (H.limit.growth hk H.result.1 hk₀.le).1
  rw [H.result.2,sub_zero] at hh
  have hc := R.tail.positive ht
  have hv := R.tail.pace
  have hd := (le_div_iff₀ (by positivity)).mp (hh.trans ((le_abs_self _).trans he))
  have hp : 0 < φ k := zero_lt_one.trans_le R.fast
  have hu := Tilt.pace_le R.fast
  have hi : 498+9/10*φ k*t ≤ clearance mass 2 f t := by
    linarith only [R.widening ht,mul_le_mul_of_nonneg_right hu ht]
  have hb := mul_le_mul hu (pow_le_pow_left₀ (by positivity) hi 2) (sq_nonneg _) hv.le
  linarith only [hd,mul_le_mul_of_nonneg_left hb (sub_pos.mpr hk₀).le]

/-- For every finite time there are arbitrarily close launches whose
unique collision comes after that time. -/
theorem delayed (T : ℝ) (ha : 0 < a) :
    ∃ k, |k| ≤ 1/100 ∧ H.tuned < k ∧ k-H.tuned < a ∧
      ∀ D f, MaximalFlight mass initial (Tilt.velocity (φ k) k) D f →
        ∃ s > T, ∀ t ≥ 0, (¬ Sundman.ordinary (f t) ↔ t = s) := by
  obtain ⟨n,hn,hg⟩ := ((H.accumulates.eventually
    (gt_mem_nhds (lt_add_of_pos_right H.tuned ha))).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (4*T)))).exists
  refine ⟨_,(H.index n).1,H.above n,by linarith only [hn],?_⟩
  intro D f g
  obtain ⟨τ,hτ⟩ := H.catalog_of_launch (H.index n).1 g
  refine ⟨τ n,by linarith only [hg,(hτ.dates n).1],?_⟩
  intro t ht
  rw [hτ.contact t ht]
  constructor
  · rintro ⟨m,rfl,hm⟩
    rw [H.ordered.injective hm]
  exact fun h => ⟨n,h,rfl⟩

end Curve

end Tidal.Shooting.Slow

end ThreeBody.Space
