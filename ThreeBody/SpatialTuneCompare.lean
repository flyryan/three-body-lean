module

public import ThreeBody.SpatialTuneDetuning

/-! # Two trial orbits at equal values of regularized time -/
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

namespace Sweep
variable (H : Sweep p k)

def point (s : ℝ) := observe H.trial.leg (H.α s)

lemma point_spin (s : ℝ) : (H.point s).j 2 = H.spin s := rfl

lemma initial : H.spin 0 = k := by rw [spin,H.ray.start,H.trial.at_launch]

lemma point_tide (s : ℝ) : ⟪(H.point s).x,(H.point s).F⟫ = H.flux s := by
  unfold point
  rw [observed_F]
  rfl

structure Matched (F : Sweep p k) (G : Sweep q l) (b δ : ℝ) : Prop where
  joint : Compare b δ F.point G.point
  initial_distance : |k-l| ≤ δ

variable {δ : ℝ}

theorem match_pair (F : Sweep p k) (G : Sweep q l) (hq : q ≤ p)
    (hd : 0 < δ) (hk : |k-l| ≤ δ) (hp : |p-q| ≤ 3*δ) :
    Matched F G (slope q) δ :=
  ⟨from_stream (F.trial.stream F.ray) (G.trial.stream G.ray) hq hd hk hp,hk⟩

namespace Matched
variable {F : Sweep p k} {G : Sweep q l} (K : Matched F G b δ)
include K

lemma near (hs : 0 ≤ s) : Near (runway b s) δ (F.point s) (G.point s) :=
  K.joint.persists hs

lemma equal_time (hs : 0 ≤ s) :
    |(F.spin s - G.spin s) - (k-l)| ≤ δ/160 := by
  have h := (component _).trans (K.joint.rotation_difference le_rfl hs)
  change |(F.spin s-G.spin s)-(F.spin 0-G.spin 0)| ≤ _ at h
  rw [F.initial,G.initial] at h
  have hz := K.joint.positive hs
  have hd := K.joint.pos
  have hb := K.joint.speed
  have hu := div_le_self hd.le hb
  rw [show runway b 0 = 480 by simp [runway]] at h
  linarith only [h,hu,show 0 ≤ 3*(δ/b)/runway b s by have := zero_lt_one.trans_le hb;positivity]

end Matched

end Sweep

end Tidal.Shooting.Slow

end ThreeBody.Space
