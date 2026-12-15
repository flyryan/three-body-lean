module

public import ThreeBody.SpaceFlyoutShootEnergy

/-! # A pair clock through repeated binary collisions -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Shooting
open BoundedPair (Tail Outcome lengthAt clearance Opening angularCost)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open RadialPhase (Leg Frequency Clock lenz vector reaction response pairing)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
variable {z : ℝ → Phase} {α : ℝ → ℝ} {Zf : ℝ → ℝ → Phase} {Vf : ℝ → Triple3}
namespace Slow

/-- Elapsed pair time has physical differential dt/r. Its inverse has
zero derivative at contact and positive derivative at ordinary times. -/
structure Change (f : ℝ → Triple3) (α : ℝ → ℝ) : Prop where
  start : α 0 = 0
  increasing : StrictMonoOn α (Ici 0)
  future : Tendsto α atTop atTop
  rate : ∀ s ≥ 0, HasDerivAt α (lengthAt f (α s)) s

lemma Change.nonneg (H : Change f α) (hs : 0 ≤ s) : 0 ≤ α s :=
  H.start.ge.trans (H.increasing.monotoneOn (mem_Ici.mpr le_rfl) hs hs)

def rate (M : Masses) (e : ℝ) (p : Phase) := β M e p * r₁ p * r₃ p

def count (M : Masses) (e : ℝ) (z : ℝ → Phase) (s : ℝ) :=
  ∫ u in (0:ℝ)..s, rate M e (z u)

lemma count_zero (M : Masses) (e : ℝ) (z : ℝ → Phase) : count M e z 0 = 0 := by
  simp [count]

lemma factor (M : Masses) (e : ℝ) (p : Phase) :
    tick M e p = r₂ p * rate M e p := by
  unfold tick rate vol
  ring

variable (H : Run M e z)
include H

lemma continuous_rate : Continuous (fun u => rate M e (z u)) := by
  have hb : Continuous (fun u => β M e (z u)) := continuous_iff_continuousAt.mpr
    fun s => (β_smooth M e (H.full s).1).continuousAt.comp H.full.cont.continuousAt
  exact (hb.mul (r₁_continuous.comp H.full.cont)).mul (r₃_continuous.comp H.full.cont)

lemma count_deriv (s : ℝ) : HasDerivAt (count M e z) (rate M e (z s)) s :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_rate H).intervalIntegrable _ _)
    ((continuous_rate H).stronglyMeasurableAtFilter _ _) (continuous_rate H).continuousAt

lemma count_cont : Continuous (count M e z) :=
  continuous_iff_continuousAt.mpr fun s => (count_deriv H s).continuousAt

lemma strict_count : StrictMono (count M e z) := by
  apply strict_clock (count_deriv H)
  · intro s
    have hb := β_pos M e (z s)
    unfold rate r₁ r₃
    positivity
  · intro s
    filter_upwards [H.clear s] with u hu
    have hd := (tick_pos M e (z u)).mpr hu
    rw [factor] at hd
    exact pos_of_mul_pos_right hd (sq_nonneg _)

end Slow

end Shooting
end Tidal

end ThreeBody.Space
