module

public import ThreeBody.SpaceFlyoutRadialSpatial
public import ThreeBody.SpaceFlyoutAxis
public import ThreeBody.SpatialAdvance
public import ThreeBody.SpatialPrepare

/-! # A continuous family of ordinary launches with continuously varying energy -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Shooting
open BoundedPair (Tail Outcome lengthAt clearance turn Opening angularCost)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open RadialPhase (Leg Frequency Clock lenz vector reaction response pairing)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
variable {z : ℝ → Phase} {α : ℝ → ℝ} {Zf : ℝ → ℝ → Phase} {Vf : ℝ → Triple3}
def family (M : Masses) (Q : Triple3) (Vf : ℝ → Triple3) :=
  fun u => M.energyOf Q (Vf u)

lemma prepare_cont (M : Masses) (Q : Triple3) (i : Choices) :
    Continuous (fun V => prepare M Q V i) := by
  let r := rootTriple Q i
  let m := fun V => momenta M V (‖r.1‖^2) (‖r.2.1‖^2) (‖r.2.2‖^2)
  have hx : Continuous m := by
    unfold m momenta centered Masses.center
    dsimp only
    fun_prop
  have hy (u : Space.U) : Continuous (canon u) :=
    (Ltmap u).continuous.const_smul (2:ℝ)
  exact continuous_const.prodMk (((hy r.1).comp hx.fst).prodMk
    (((hy r.2.1).comp hx.snd.fst).prodMk ((hy r.2.2).comp hx.snd.snd)))

lemma energy_cont (M : Masses) (Q : Triple3) (hc : Continuous Vf) :
    Continuous (family M Q Vf) := by
  unfold family Masses.energyOf Masses.spread Masses.relative
  simp only [real_inner_self_eq_norm_sq]
  fun_prop

structure Launch (M : Masses) (Q : Triple3) (Vf : ℝ → Triple3) where
  state : ℝ → ℝ → Phase
  ordinary : Sundman.ordinary Q
  starts : ∀ u, Start M Q (Vf u) (state u)
  initial : Continuous (fun u => state u 0)
  energy : Continuous (family M Q Vf)

theorem launch_exists (M : Masses) (ho : Sundman.ordinary Q)
    (hc : Continuous Vf) : Nonempty (Launch M Q Vf) := by
  have hr (u : ℝ) := ((preferred_covers ho).ready M (Vf u)).run
  choose z hz hp using hr
  have h₀ : (fun u => z u 0) = fun u => prepare M Q (Vf u) (preferred Q) := funext hp
  exact ⟨⟨z,ho,hz,by rw [h₀]; exact (prepare_cont M Q _).comp hc,energy_cont M Q hc⟩⟩

namespace Launch
variable (g : Launch M Q Vf)

def orbitAt (u : ℝ) := solution M Q (Vf u) (g.state u)
def live (u : ℝ) := lifetime M (family M Q Vf u) (g.state u)
def time (u : ℝ) := Space.clock M (family M Q Vf u) (g.state u)

lemma maximal (u : ℝ) : MaximalFlight M Q (Vf u) (g.live u) (g.orbitAt u) :=
  (g.starts u).maximal g.ordinary

lemma variation (u : ℝ) (hs : 0 ≤ s) :
    ContinuousAt (fun b => g.state b s) u ∧ ContinuousAt (fun b => g.time b s) u :=
  advance_cont (M:=M) (z:=g.state) (e:=family M Q Vf)
    (Eventually.of_forall fun b => (g.starts b).motion)
    g.energy.continuousAt g.initial.continuousAt s hs

end Launch

end Shooting
end Tidal

end ThreeBody.Space
