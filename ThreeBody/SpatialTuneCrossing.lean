module

public import ThreeBody.SpatialTuneBarrier

/-! # A single crossing of zero angular momentum -/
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

open Tilt (base_norm axis_norm pace_min initial_radius initial_offset oblique torque_sign drive factor factor_rate factor_pos)
open RadialPhase (response)

namespace Trial
variable (H : Trial p k D f)
include H

/-- The signed spin has at most one zero, always crossed from below. -/
theorem single (ht : 0 ≤ t) (hs : t < s) (hp : 0 ≤ signed f t) : 0 < signed f s := by
  by_contra! hb
  have hz := fun {a} (ha : a ∈ Icc t s) => H.vanishes ht hs.le hp hb ha
  have he : ∀ᶠ u in 𝓝[>] t, Sundman.ordinary (f u) :=
    (H.physical ht).isolated.filter_mono (nhdsGT_le_nhdsNE t)
  obtain ⟨u,hu,ho⟩ := ((show ∀ᶠ u in 𝓝[>] t, u ∈ Ioo t s from Ioo_mem_nhdsGT hs).and he).exists
  have hr : 0 < lengthAt f u := norm_pos_iff.mpr ((ordinary_edges _).mp ho).2.1
  have ht₁ := ht.trans hu.1.le
  have hj := hz (a:=u) ⟨hu.1.le,hu.2.le⟩
  have hd := H.aimed ht₁ hr (by rw [hj,abs_zero,mul_zero];exact hr.le)
  obtain ⟨v,hv,hh⟩ := Tilt.rises (H.signed_rate ht₁) hd hu.2
  rw [hj,hz (a:=v) ⟨hu.1.le.trans hv.1.le,hv.2.le⟩] at hh
  exact (lt_irrefl _) hh

end Trial

end Tidal.Shooting.Slow

end ThreeBody.Space
