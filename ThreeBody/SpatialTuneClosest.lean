module

public import ThreeBody.SpatialTuneBracket

/-! # Two-sided closest-approach bounds over the entire future -/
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

lemma pass (F : Sweep (φ k) k) (n : ℕ) :
    246/1000*(k-H.contact n)^2 ≤ lengthAt F.f (F.date n) ∧
      lengthAt F.f (F.date n) ≤ 254/1000*(k-H.contact n)^2 := by
  have he := (H.response n F.trial.small (H.index n).1).1
  rw [F.measure_eq,(H.index n).2,sub_zero] at he
  exact (F.peri n).of_error he

theorem always (F : Sweep (φ k) k) (ht : 0 ≤ t) :
    246/1000*(H.margin k)^2 ≤ lengthAt F.f t := by
  refine F.minimize ?_ (fun n => ?_) ht
  · linarith only [pow_le_pow_left₀ (H.nonnegative k) (H.margin_bound F.trial.small) 2]
  have he := pow_le_pow_left₀ (H.nonnegative k) (H.margin_pass k n) 2
  rw [sq_abs] at he
  linarith only [he,(H.pass F n).1]

lemma best (F : Sweep (φ k) k) (hh : ∀ t ≥ 0, a ≤ lengthAt F.f t) :
    a ≤ 254/1000*(H.margin k)^2 := by
  have hb (n : ℕ) : a ≤ 254/1000*(k-H.contact n)^2 :=
    (hh _ (F.date_pos n).le).trans (H.pass F n).2
  obtain ⟨b,hb',he⟩ := H.nearest k
  rw [he,sq_abs]
  rcases hb' with he|⟨n,rfl⟩
  · rw [show b = H.tuned from he]
    exact ge_of_tendsto (((H.accumulates.const_sub k).pow 2).const_mul (254/1000:ℝ))
      (Eventually.of_forall hb)
  exact hb n

/-- A uniform estimate for the infimum across the entire future.
The infimum is allowed to be unattained. -/
theorem all_time (F : Sweep (φ k) k) :
    let r := sInf (lengthAt F.f '' Ici 0)
    246/1000*(H.margin k)^2 ≤ r ∧ r ≤ 254/1000*(H.margin k)^2 := by
  have ha : (lengthAt F.f '' Ici 0).Nonempty := ⟨_,0,le_rfl,rfl⟩
  have hb : BddBelow (lengthAt F.f '' Ici 0) := by
    refine ⟨0,?_⟩
    rintro _ ⟨t,_,rfl⟩
    exact norm_nonneg _
  refine ⟨le_csInf ha ?_,H.best F (fun t ht => csInf_le hb ⟨t,ht,rfl⟩)⟩
  rintro _ ⟨t,ht,rfl⟩
  exact H.always F ht

theorem positive_gap (F : Sweep (φ k) k) :
    (∃ a > 0, ∀ t ≥ 0, a ≤ lengthAt F.f t) ↔ k ∉ H.spectrum := by
  constructor
  · rintro ⟨a,ha,hg⟩ hk
    have h := H.best F hg
    rw [margin,Metric.infDist_zero_of_mem hk] at h
    norm_num at h
    exact ha.not_ge h
  intro hk
  have hp : 0 < H.margin k :=
    (H.nonnegative k).lt_of_ne (Ne.symm (mt
      (H.compact.isClosed.mem_iff_infDist_zero H.inhabited).mpr hk))
  exact ⟨_,by positivity,fun _ ht => H.always F ht⟩

end Curve

end Tidal.Shooting.Slow

end ThreeBody.Space
