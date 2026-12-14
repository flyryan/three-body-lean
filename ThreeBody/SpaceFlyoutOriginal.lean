module

public import ThreeBody.SpaceFlyoutBridge
public import ThreeBody.SpatialBurrauLedger
public import ThreeBody.SpatialBurrauBoth

/-! # The total-energy criterion on the exact 3,4,5 problem -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open Burrau
namespace Flyout

variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S t s z u v a b c d r e k L j : ℝ}

open Seven (masses initial)

lemma burrau_offset (P : Triple3) : offset masses P = away P := by
  rw [offset_eq,away,show left masses = 4/9 by norm_num [left,masses],
      show right masses = 5/9 by norm_num [right,masses]]
  module

/-- The general test at the terminal box of the at-rest 3,4,5 certificate.
Only the four coarse exit bounds are needed for this implication. -/
theorem burrau_gate (h : Newton.Burrau.Exit P Z) :
    Ready masses 2 (7/4) (1/10) (-12) P Z ∧ 32 ≤ ‖offset masses P‖ := by
  have hd := Burrau.to_departure h
  have hr : 32 ≤ ‖offset masses P‖ := by rw [burrau_offset]; exact hd.far
  have hs : 2 ≤ speed masses P Z := by
    rw [speed, Early.outward, burrau_offset, burrau_offset]
    exact (le_div_iff₀ (by linarith only [hd.far] : 0 < ‖away P‖)).mpr hd.speed
  refine ⟨⟨⟨by norm_num,by norm_num,by norm_num,?_⟩,hd.close,by linarith only [hr],
    by linarith only [hs],?_,?_⟩,hr⟩
  · norm_num [budget,outerMass,Masses.total,masses]
  · have hb : 2*factor masses / ‖offset masses P‖ ≤ 26/32 := by
      rw [div_le_iff₀ (by linarith only [hr] : 0 < ‖offset masses P‖),
        show 2*factor masses = 26 by norm_num [factor,masses,Masses.total]]
      linarith only [hr]
    rw [credit]
    linarith only [hb,pow_le_pow_left₀ (by norm_num) hs 2]
  exact le_trans (by norm_num [masses]) hd.rotation

theorem burrau_ray (H : MaximalFlight masses Q V D f) (he : masses.energyOf Q V ≤ -12)
    (hh : FiniteLeg D f) :
    Ray masses 72 (1/2500) (1/1800) 2 32 (7/4) f D := by
  obtain ⟨hg,hr⟩ := burrau_gate hh.2
  exact ray_of_leg H he (by norm_num) (by norm_num) le_rfl hh.1 hg
    (by norm_num [floorRadius,masses]) (by norm_num [floorRadius,masses]) hr

theorem burrau_box {ε : ℚ} (h : ReachesBox ε) (p : Nearby (ε:ℝ) Q V) :
    ∃! f, Permanent masses 72 (1/2500) (1/1800) 2 32 (7/4) Q V f :=
  permanent p.ordinary (by norm_num) (by norm_num)
    (fun H => burrau_ray H p.energy (h.specialize p H))
    (fun H => burrau_ray H p.neg.energy (h.specialize p.neg H))

/-- Applied to a joined arithmetic proof for the actual 3,4,5 initial data. -/
theorem burrau_ledger (h : Newton.Radix.Ledger Newton.Radix.release Newton.Burrau.terminal)
    (hp : Newton.Family.Box9 (1/2^1200) Q initial) (hv : Newton.Family.Box9 (1/2^1200) V 0) :
    ∃! f, Permanent masses 72 (1/2500) (1/1800) 2 32 (7/4) Q V f := by
  apply burrau_box (ε := 1/2^1200) (fun H ha => h.near H ha)
  exact ⟨Newton.Radix.witness_radius,by push_cast; exact hp,by push_cast; exact hv⟩

end Flyout

end ThreeBody.Space
