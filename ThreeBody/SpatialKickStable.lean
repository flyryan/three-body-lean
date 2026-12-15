module

public import ThreeBody.SpatialKickLate

/-! # A strict escape test is open and the recurrence condition is closed -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Retune
open Burrau
open Flyout (innerMass outerMass inner_pos outer_pos)
open Shooting.Inclined (total angular_vector)
open BoundedPair (Trial Outcome)
open LongRange (Contacts RepeatTest moment_scale moment_add moment_self)
open Average (area_right)
variable {M : Masses} {Q V P Z : Triple3} {x y u v w z a b d c : E}
  {p q t s r ε α β : ℝ} {D : Set ℝ} {f : ℝ → Triple3}

open LongRange (median)
open BoundedPair (Five spare)

lemma same_outcome (M : Masses) (Q : Triple3) (h : Ready M Q V) :
    ∀ᶠ Z in 𝓝 V, Ready M Q Z := by
  let B := M.m₂+M.m₃
  let j := ⟪Detection.observer M Q,Detection.observer M Q⟫
  let d := fun Z => ⟪Detection.observer M Q,Detection.observer M Z⟫
  let e := fun Z => M.energyOf Q Z
  let g := fun Z => spare M.m₁ B M.total (e Z) j (d Z)
  have hd : Continuous d := by unfold d Detection.observer pair; fun_prop
  have he : Continuous e := by unfold e Masses.energyOf Masses.spread Masses.relative; fun_prop
  have hg : Continuous g := by unfold g spare; fun_prop
  have hf : Continuous (fun Z => (d Z ^ 2)^2) := (hd.pow 2).pow 2
  have hp : Continuous (fun Z => (g Z)^2) := hg.pow 2
  filter_upwards [(hd.tendsto V).eventually (lt_mem_nhds (Five.out h)),
    (hf.tendsto V).eventually (lt_mem_nhds (Five.fast h)),
    (hg.tendsto V).eventually (lt_mem_nhds (Five.room h)),
    (hp.tendsto V).eventually (lt_mem_nhds (Five.surplus h))] with Z h₀ h₁ h₂ h₃
  exact ⟨Five.size h,h₀,h₁,h₂,h₃⟩

lemma closed_test (M : Masses) (Q : Triple3) :
    IsClosed {Z : Triple3 | RepeatTest M Q Z} := by
  have hm : Continuous median := by unfold median; fun_prop
  have hx : Continuous pair := by unfold pair; fun_prop
  have ha : Continuous (fun z => moment (pair Q) (pair z)) :=
    Average.cross_cont.comp (continuous_const.prodMk hx)
  have hb : Continuous (fun z => moment (pair Q) (median z)) :=
    Average.cross_cont.comp (continuous_const.prodMk hm)
  have hd : Continuous (fun z => ⟪median z,pair Q⟫) := by fun_prop
  simp only [RepeatTest,ofPred_and,ofPred_or]
  exact (isClosed_eq ha continuous_const).inter
    (((isClosed_const).inter (isClosed_eq hb continuous_const)).union
      (isClosed_const.inter (isClosed_const.inter (isClosed_eq hd continuous_const))))

end Tidal.Retune

end ThreeBody.Space
