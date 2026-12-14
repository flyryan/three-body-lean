module

public import ThreeBody.SpaceFlyoutMargins
public import ThreeBody.SpaceFlyoutOriginal

/-! # Detection on the original 3–4–5 terminal enclosure -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal

namespace Detection
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j : ℝ}

open Seven (masses initial)

lemma burrau_margins : Margins masses (26/5) 32 2 (1/4) := by
  constructor <;> norm_num [gm,gravity,attraction,masses,Masses.total]

/-- Only coarse terminal inequalities and an upper bound on total
energy are needed to evaluate the six comparisons at this instant. -/
theorem burrau_exit (h : Newton.Burrau.Exit P Z) (he : masses.energyOf P Z ≤ -12) :
    Test masses P Z := by
  have hd := Burrau.to_departure h
  obtain ⟨ha,hR⟩ := Flyout.burrau_gate h
  have hr : Flyout.Room masses 2 P := ⟨ha.dist.le,ha.small.le,ha.test.length⟩
  have hb := hr.energy he ha.surplus
  have hv : 2 ≤ Flyout.speed masses P Z := by
    rw [Flyout.speed,Early.outward,Flyout.burrau_offset,Flyout.burrau_offset]
    exact (le_div_iff₀ (by linarith only [hd.far] : 0 < ‖away P‖)).mpr hd.speed
  refine burrau_margins.imply h.1 (d := 90/13) (by norm_num)
    (by norm_num [gm,masses]) ?_ hR hv ?_
  · norm_num [specific,gm,masses,Flyout.innerMass,Flyout.budget,
      Flyout.outerMass,Masses.total,div_eq_mul_inv] at hb ⊢
    linarith only [hb]
  · refine hd.rotation.trans ?_
    have hk := PiLp.norm_apply_le (spin P Z) 2
    simpa [spin,moment,Burrau.turn,det,Real.norm_eq_abs] using hk

theorem burrau_time {ε : ℚ} (h : ReachesBox ε) (p : Nearby (ε:ℝ) Q V)
    (H : MaximalFlight masses Q V D f) :
    72 ∈ D ∧ Test masses (f 72) (deriv f 72) := by
  obtain ⟨hi,hx⟩ := h.specialize p H
  obtain ⟨ht,ha⟩ := hi 72 (by norm_num)
  have hr := (H.flight.laws 72 ht).regular (ha.ordinary (by norm_num))
  exact ⟨ht,burrau_exit hx (hr.1.le.trans p.energy)⟩

theorem burrau_detection (h : Newton.Radix.Ledger Newton.Radix.release Newton.Burrau.terminal)
    (hp : Newton.Family.Box9 (1/2^1200) Q initial) (hv : Newton.Family.Box9 (1/2^1200) V 0)
    (H : MaximalFlight masses Q V D f) :
    72 ∈ D ∧ Test masses (f 72) (deriv f 72) := by
  refine burrau_time (ε := 1/2^1200) (fun A ha => h.near A ha) ?_ H
  exact ⟨Newton.Radix.witness_radius,by push_cast; exact hp,by push_cast; exact hv⟩

end Detection

end Tidal

end ThreeBody.Space
