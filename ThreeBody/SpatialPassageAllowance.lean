module

public import ThreeBody.SpatialPassageBoxes

/-! # A two-sided tidal allowance for the first triangle -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Passage
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open RadialPhase (Linear Repeats profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

open Flyout (left right)

open RadialPhase (Clock instant lenz pairing)
open Average (minima minima_top at_minima)
variable {m : ℕ}
open Seven (masses)

def allowance : Bounds masses := ⟨2,1,1,1/10,by norm_num,by norm_num [left,masses],
  by norm_num [right,masses],by norm_num,by norm_num⟩

lemma allowance_gap (h : Newton.Burrau.Exit P Z) : 30 ≤ allowance.gap P := by
  change 30 ≤ ‖Flyout.offset masses P‖ - 1*2
  linarith only [(Flyout.burrau_gate h).2]

lemma allowance_loss (hg : 30 ≤ allowance.gap P) :
    allowance.tail allowance.work P ≤ 1/100 ∧ allowance.tail allowance.torque P ≤ 1/100 := by
  have hk : allowance.cap = 3 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num [allowance,gm,masses]) (by norm_num)).mpr
    norm_num [allowance,gm,masses]
  have hw : allowance.work = 18 := by rw [Bounds.work,hk];norm_num [masses]
  have ht : allowance.torque = 18 := by norm_num [Bounds.torque,allowance,masses]
  have hs := pow_le_pow_left₀ (by norm_num) hg 2
  have hp : 0 < allowance.gap P := by linarith only [hg]
  rw [hw,ht,and_self,Bounds.tail,show allowance.v = 1 from rfl,div_le_iff₀ (by positivity)]
  linarith only [hs]

lemma allowance_energy (h : Newton.Burrau.Exit P Z) (he : masses.energyOf P Z ≤ -12) :
    specific masses P Z ≤ -(90/13) := by
  obtain ⟨ha,_⟩ := Flyout.burrau_gate h
  have hr : Flyout.Room masses 2 P := ⟨ha.dist.le,ha.small.le,ha.test.length⟩
  have hb := hr.energy he ha.surplus
  norm_num [specific,gm,masses,Flyout.innerMass,Flyout.budget,
    Flyout.outerMass,Masses.total,div_eq_mul_inv] at hb ⊢
  linarith only [hb]

theorem adjustable (h : Newton.Burrau.Exit P Z) (he : masses.energyOf P Z ≤ -12) :
    allowance.Check P Z := by
  have hd := Burrau.to_departure h
  have hg := allowance_gap h
  have hp : 0 < allowance.gap P := by linarith only [hg]
  have hs : 2 ≤ Flyout.speed masses P Z := by
    rw [Flyout.speed,Early.outward,Flyout.burrau_offset,Flyout.burrau_offset]
    exact (le_div_iff₀ (by linarith only [hd.far] : 0 < ‖Burrau.away P‖)).mpr hd.speed
  obtain ⟨hw,ht⟩ := allowance_loss hg
  refine ⟨hp,by linarith only [hs],?_,?_,?_⟩
  · have hu : 2*(masses.G*masses.total)/allowance.gap P ≤ 24/30 := by
      rw [div_le_iff₀ hp,show 2*(masses.G*masses.total)=24 by norm_num [masses,Masses.total]]
      linarith only [hg]
    rw [Bounds.surplus,show allowance.v = 1 from rfl]
    linarith only [hu,pow_le_pow_left₀ (by norm_num) hs 2]
  · rw [show gm masses/allowance.L = 9/2 by norm_num [gm,masses,allowance]]
    linarith only [hw,allowance_energy h he]
  have hj : 1/4 ≤ ‖spin P Z‖ := by
    refine hd.rotation.trans ?_
    have hk := PiLp.norm_apply_le (spin P Z) 2
    simpa [spin,moment,Burrau.turn,det,Real.norm_eq_abs] using hk
  rw [show allowance.j = 1/10 from rfl]
  linarith only [ht,hj]

end Tidal.Passage

end ThreeBody.Space
