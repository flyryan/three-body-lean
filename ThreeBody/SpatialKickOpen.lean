module

public import ThreeBody.SpatialKickDistinct

/-! # The finite escape inequalities hold throughout a neighborhood -/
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

/-- A finite sufficient test for linear escape with a bounded pair. -/
def Ready (M : Masses) (Q V : Triple3) := Trial M (M.energyOf Q V) Q V

lemma Ready.radial (h : Ready M Q V) : 0 < ⟪Flyout.offset M Q,Flyout.offset M V⟫ := by
  have hp := add_pos M.h₂ M.h₃
  have ho := BoundedPair.Five.out h
  rw [Detection.observer_eq,Detection.observer_eq,real_inner_smul_left,
    real_inner_smul_right] at ho
  exact pos_of_mul_pos_right (pos_of_mul_pos_right ho hp.le) hp.le

open BoundedPair (Five spare)

lemma nearby {A B m n e W i j z : ℝ} (h : Five A B m n e W i j z) :
    ∀ᶠ u in 𝓝 z, Five A B m n e W i j u := by
  have hf : Continuous (fun u : ℝ => (u^2)^2) := by fun_prop
  have hr : Continuous (fun u => spare A B m e j u) := by unfold spare; fun_prop
  have hs : Continuous (fun u => (spare A B m e j u)^2) := hr.pow 2
  filter_upwards [lt_mem_nhds h.out,(hf.tendsto z).eventually (lt_mem_nhds h.fast),
    (hr.tendsto z).eventually (lt_mem_nhds h.room),(hs.tendsto z).eventually
      (lt_mem_nhds h.surplus)] with _ h₀ h₁ h₂ h₃
  exact ⟨h.size,h₀,h₁,h₂,h₃⟩

theorem nearby_trial (M : Masses) (Q : Triple3) {e : ℝ} (h : Trial M e Q V) :
    ∀ᶠ Z in 𝓝 V, Trial M e Q Z := by
  have hc : Continuous (fun Z => ⟪Detection.observer M Q,Detection.observer M Z⟫) := by
    unfold Detection.observer pair
    fun_prop
  exact (hc.tendsto V).eventually (nearby h)

theorem Directions.ready (g : Directions M Q V) (h : Ready M Q V) :
    ∀ᶠ t in 𝓝 0, Ready M Q (g.launch t) := by
  have ht := g.continuous.tendsto 0
  rw [g.original] at ht
  filter_upwards [ht.eventually (nearby_trial M Q h)] with t h'
  rw [Ready,(g.same t).energy]
  exact h'

end Tidal.Retune

end ThreeBody.Space
