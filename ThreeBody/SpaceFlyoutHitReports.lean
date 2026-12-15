module

public import ThreeBody.SpaceFlyoutSeparation

/-! # Exact observations at every collision of an escaping example -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Ejection
open Detection (outerRadius innerRadius gravity rho slope height)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}

lemma Signal.smaller {L' : ℝ} (hi : Signal M L f t) (hh : L' ≤ L) :
    Signal M L' f t := by
  have hm : distance M L f t ≤ distance M L' f t := by
    apply min_le_min
    · exact sub_le_sub_left (mul_le_mul_of_nonneg_left hh two_pos.le) _
    exact sub_le_sub_left hh _
  obtain ⟨hp,hq,hr⟩ := hi
  exact ⟨hp.trans_le hm,hq,(div_le_div_of_nonneg_left
    (mul_pos two_pos (Detection.positive_gravity M)).le hp hm).trans_lt hr⟩

lemma Short.conservative (h : Short M e L) : scale M e ≤ L := by
  rw [scale,div_le_iff₀ (neg_pos.mpr h.negative),mul_comm]
  exact (div_le_iff₀ h.pos).mp h.holds

namespace Recurrent

lemma always (A : MaximalFlight system startPos startVel D f) (ht : 0 ≤ t) :
    Signal system (scale system (system.energyOf startPos startVel)) f t := by
  obtain ⟨_,_,hx⟩ := (initial A).1.exit (journey A) short A.flight.origin
  exact (hx.signal ht).smaller short.conservative

/-- Every regularized lift from the stated release passes the exact
observation test at every nonnegative time, even at each contact. -/
theorem at_clock {z : ℝ → Phase} (H : Start system startPos startVel z)
    (ht : 0 ≤ clock system (system.energyOf startPos startVel) z t) :
    Report system (system.energyOf startPos startVel) (z t) := by
  rw [clock_signal H.motion short.negative (system.center startPos) (system.center startVel)]
  exact always (H.maximal ordinary) ht

/-- A contact with a positive report in each open time window.
The existence of the instant does not require an exact numerical root. -/
theorem recurrent_reports {z : ℝ → Phase} (H : Start system startPos startVel z)
    (hs : 0 ≤ s) :
    ∃ u, clock system (system.energyOf startPos startVel) z u ∈ Ioo s (s+4) ∧
      r₂ (z u) = 0 ∧ Report system (system.energyOf startPos startVel) (z u) := by
  have A := H.maximal ordinary
  obtain ⟨t,ht,hx⟩ := contacts A hs
  obtain ⟨u,rfl⟩ := (permanent A).future (hs.trans ht.1.le)
  refine ⟨u,ht,?_,at_clock H (hs.trans ht.1.le)⟩
  simp only [solution,path,H.motion.point,shiftBy,Prod.snd_add,Prod.fst_add,diag,
    add_left_inj] at hx
  rw [←(gap_norms (H.motion.valid u)).2.1,hx,sub_self,norm_zero]

/-- One exact release, both executable verdicts, an all-time escape
bound and infinitely many contacts with the detector still defined. -/
theorem contrast :
    Enclosures.Depart.launch input 32 = true ∧
    (∀ n, Enclosures.Detect.step input n = false) ∧
    ∃ D f, MaximalFlight system startPos startVel D f ∧ Ejected D f ∧
      ¬ Detection.Hyperbolic system D f ∧ Persistent D f ∧
      ∀ s ≥ 0, ∃ t ∈ Ioo s (s+4), (f t).2.1 = (f t).2.2 ∧
        Signal system (scale system (system.energyOf startPos startVel)) f t := by
  obtain ⟨D,f,A⟩ := spatial system startPos startVel ordinary
  refine ⟨launch,excluded,D,f,A,escapes A,no_floor A,permanent A,?_⟩
  intro s hs
  obtain ⟨t,ht,hx⟩ := contacts A hs
  exact ⟨t,ht,hx,always A (hs.trans ht.1.le)⟩

end Recurrent

end Ejection
end Tidal

end ThreeBody.Space
