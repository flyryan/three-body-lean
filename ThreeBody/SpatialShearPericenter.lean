module

public import ThreeBody.SpatialShearMinimum

/-! # A narrow quadratic band at every closest pass -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shear
open Burrau
open Flyout (innerMass outerMass inner_pos outer_pos)
open Shooting.Inclined (total angular_vector)
open BoundedPair (Tail Trial Outcome turn lengthAt clearance)
open Ejection (jacobi separation radialSpeed)
open Detection (innerRadius rho)
open RadialPhase (Leg lenz reaction response)
open LongRange (Contacts RepeatTest moment_scale moment_add moment_self)
open Average (area_right)
open Beyond (combined ratio outer)
variable {M : Masses} {Q V P Z : Triple3} {X Y : ℝ → E}
  {x y z u w K N : E} {D : Set ℝ} {f : ℝ → Triple3}
  {p q t s r T e v L a b c d j k S A B R σ : ℝ}

namespace Example
open Shooting.Tilt (mass base normal base_norm normal_norm weight gravity)
open Retune (Same shift shift_pair shift_outer)

variable (H : MaximalFlight mass lineUp V D f) (h : Profile p s V)
include H h


omit H in
lemma square_bound :
    ((10001/10000)*|s|)^2 < 1/200000 := by
  exact (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left h.bound (by norm_num : (0:ℝ) ≤ 10001/10000)) 2).trans_lt
      (by norm_num)

/-- Every future local minimum falls in this band. Its relative width
is independent of the size of the velocity perturbation. -/
theorem band (hs : s ≠ 0) (ht : 0 ≤ t) (he : IsLocalMin (lengthAt f) t) :
    24995/100000 * s ^ 2 < lengthAt f t ∧
      lengthAt f t < 25006/100000 * s ^ 2 := by
  have hm := (separation_bounds H h hs ht).2.2.1
  have hb := pow_le_pow_left₀ (norm_nonneg _) (momentum_upper H h ht) 2
  have hx := (small_minimum H h hs ht he).trans (hb.trans (square_bound h).le)
  have hr : 0 < lengthAt f t := lt_of_le_of_lt (by positivity) hm
  have hh := (apsis H h hs ht he).trans hb
  rw [mul_pow,sq_abs] at hh
  exact ⟨hm,by linarith only [hh,hr,mul_le_mul_of_nonneg_left hx hr.le]⟩

theorem close_in_every_window (hs : s ≠ 0) (hT : 0 ≤ T) :
    ∃ t ∈ Ioo T (T+15), IsLocalMin (lengthAt f) t := by
  obtain ⟨a,ha,ha'⟩ := outside H h hs hT
  obtain ⟨b,hb,hb'⟩ := outside H h hs (by linarith only [hT] : 0 ≤ T+14)
  obtain ⟨x,hx,hx'⟩ := inside H h (by linarith only [hT] : 0 ≤ T+1)
  have hl : lengthAt f x < 1/10 := hx'.trans_lt ((square_bound h).trans (by norm_num))
  have hm : x ∈ Icc a b := ⟨ha.2.trans hx.1.le,by linarith only [hx.2,hb.1]⟩
  have hu : 0 ≤ a := hT.trans ha.1
  obtain ⟨v,_,hT'⟩ := leaves H h
  have hc : ContinuousOn (lengthAt f) (Icc a b) :=
    fun _ hy => ((pair_cont.continuousAt.comp
      (H.flight.laws _ (hT'.future (hu.trans hy.1))).cont).norm).continuousWithinAt
  obtain ⟨t,ht,he⟩ := isCompact_Icc.exists_isMinOn ⟨x,hm⟩ hc
  have hsmall := (he hm).trans_lt hl
  have hh : a < t := ht.1.lt_of_ne (fun h => hsmall.not_ge (h ▸ ha'.le))
  have hk : t < b := ht.2.lt_of_ne (fun h => hsmall.not_ge (h.symm ▸ hb'.le))
  exact ⟨t,⟨ha.1.trans_lt hh,by linarith only [hk,hb.2]⟩,he.isLocalMin (Icc_mem_nhds hh hk)⟩

theorem central (hz : s = 0) (hT : 0 ≤ T) :
    ∃ t ∈ Ioo T (T+13), lengthAt f t = 0 := by
  obtain ⟨t,ht,hc⟩ := inside H h hT
  rw [hz,abs_zero,mul_zero,zero_pow (by decide : 2 ≠ 0)] at hc
  exact ⟨t,ht,le_antisymm hc (norm_nonneg _)⟩

end Example

end Tidal.Shear

end ThreeBody.Space
