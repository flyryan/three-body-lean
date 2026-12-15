module

public import ThreeBody.SpatialKickStable
public import ThreeBody.SpaceFlyoutCoulombApplication
public import ThreeBody.SpaceFlyoutCoulombThreeWays

/-! # Finite contact is open in velocity and dense even at fixed energy and momenta -/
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

open LongRange (shocks)

/-- The full family characterizes the repeated-collision launch. -/
theorem arc_iff (ho : Sundman.ordinary Q) :
    Arc M Q V ↔ Ready M Q V ∧ RepeatTest M Q V := by
  refine ⟨?_,fun h => arc ho h.1 h.2⟩
  rintro ⟨W,_,_,hz,_,_,h⟩
  obtain ⟨r,hr,hs⟩ := h 1 one_pos
  obtain ⟨_,hv,hf⟩ := hs 0 (by simpa using hr)
  rw [hz] at hv hf
  obtain ⟨⟨D,f,H⟩,hh⟩ := hf
  exact ⟨hv,(hv.infinite ho H).mp ((hh D f H).2.2.mpr rfl)⟩

/-- A ball in the full velocity space, allowing the energy and momenta to vary. -/
def StableFinite (M : Masses) (Q V : Triple3) :=
  ∃ r > (0:ℝ), ∀ Z : Triple3, dist Z V < r → Ready M Q Z ∧ Fate M Q Z False

theorem stable_iff (ho : Sundman.ordinary Q) (h : Ready M Q V) :
    StableFinite M Q V ↔ ¬RepeatTest M Q V := by
  constructor
  · rintro ⟨r,hr,hs⟩ hi
    obtain ⟨_,⟨D,f,H⟩,hh⟩ := hs V (by simpa using hr)
    exact (hh D f H).2.2.mp ((h.infinite ho H).mpr hi)
  intro hn
  have hp : ∀ᶠ Z in 𝓝 V, ¬RepeatTest M Q Z :=
    (closed_test M Q).isOpen_compl.eventually_mem hn
  apply Metric.eventually_nhds_iff.mp
  filter_upwards [same_outcome M Q h,hp] with Z hz hu
  refine ⟨hz,spatial M Q Z ho,fun D f H => ?_⟩
  have he := hz.physical ho H
  exact ⟨LongRange.complete_future H he.1,he,(hz.infinite ho H).trans (iff_false_intro hu)⟩

theorem stable_or_arc (ho : Sundman.ordinary Q) (h : Ready M Q V) :
    StableFinite M Q V ↔ ¬Arc M Q V := by
  rw [stable_iff ho h,arc_iff ho,and_iff_right h]

/-- Both sides use the same masses and positions. A neighborhood of the
second launch has only finitely many contacts, even without constraints. -/
theorem constrained_density (ho : Sundman.ordinary Q) (h : Ready M Q V) (hε : 0 < ε) :
    ∃ Z, dist Z V < ε ∧ Same M Q V Z ∧ StableFinite M Q Z := by
  by_cases hi : RepeatTest M Q V
  · obtain ⟨W,_,_,_,hsame,hspin,hsmall⟩ := arc ho h hi
    obtain ⟨r,hr,h⟩ := hsmall ε hε
    have hp : 0 < r/2 := by linarith only [hr]
    obtain ⟨hδ,hr',_⟩ := h (r/2) (by rw [abs_of_pos hp]; linarith only [hr])
    exact ⟨_,hδ,hsame _,(stable_iff ho hr').mpr (fun hx => hspin _ hp.ne' hx.1)⟩
  exact ⟨V,by simpa using hε,⟨rfl,rfl,rfl,rfl,fun _ _ => rfl⟩,(stable_iff ho h).mpr hi⟩

end Tidal.Retune

end ThreeBody.Space
