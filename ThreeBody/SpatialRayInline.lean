module

public import ThreeBody.SpatialRayOpposite

/-! # Putting the prescribed contact on a fixed line -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A B w : E} {e h ι : ℝ}
open Flyout (left right innerMass)
open BoundedPair (binding)
open Burrau (pair)
open Ejection.Line (pt)

namespace Fork

open Ejection.Line (Inline)
open Ejection.Frame (send)
local notation "φ" => Ejection.Line.flip

lemma invariant (H : Greatest M e (x,0,0) 0 y d pair Prod.fst D f)
    (hx : φ x=x) (hy : φ y=y) (hd : φ d=d) :
    ∀ t ∈ D, Inline (f t) := by
  have hu : Junction M (fun u => send φ (f u)) (x,0,0) pair Prod.fst 0 y d := by
    refine ⟨by simp [H.data.position,send,hx],?_,?_,?_⟩
    · have hv := Ejection.Frame.one_rate φ H.data.center
      rw [map_zero] at hv
      unfold track
      simp only [Ejection.Frame.center]
      exact hv
    · have hv := Ejection.Frame.one_rate φ H.data.spectator
      rw [hy] at hv
      exact hv
    have hv := (Ejection.Line.flip.continuous.tendsto d).comp H.data.ray
    rw [hd] at hv
    apply hv.congr'
    filter_upwards with t
    simp only [Function.comp_apply,pair,send,←map_sub,unitEdge,
      LinearIsometry.norm_map,map_smul]
  have he := (H.unique D _ (Ejection.Frame.flight φ H.flight) hu).2
  exact fun _ ht => (he ht).symm

lemma inline_contact (M : Masses) (e : ℝ) (hx : 0 < ‖x‖) (hd : ‖d‖=1)
    (h₁ : φ x=x) (h₂ : φ y=y) (h₃ : φ d=d) :
    ∃ D f, Sight M e D f 0 d ∧ jacobi M f 0=x ∧ deriv (jacobi M f) 0=y ∧
      ∀ t∈D, Inline (f t) := by
  have hp := add_pos M.h₂ M.h₃
  have ht := M.total_pos
  obtain ⟨D,f,H⟩ := binary₂ M e (x,0,0) 0 (((M.m₂+M.m₃)/M.total) • y) d
    rfl (norm_pos_iff.mp hx).symm hd
  have hj := H.data
  refine ⟨D,f,⟨⟨H.flight,H.flight.origin,?_⟩,hd,hj.ray⟩,?_,?_,
    invariant H h₁ (by rw [map_smul,h₂]) h₃⟩
  · simp [lengthAt,Detection.innerRadius,hj.position,pair]
  · simp [jacobi,hj.position,Flyout.offset,pair]
  have hh := (hj.spectator.sub hj.center).const_smul (M.total/(M.m₂+M.m₃))
  rw [sub_zero,smul_smul,show M.total/(M.m₂+M.m₃)*((M.m₂+M.m₃)/M.total)=1 by
    field_simp,one_smul] at hh
  unfold jacobi
  simp only [Ejection.centered_offset]
  exact hh.deriv

lemma inline_velocity (H : Flight M e D f) (ha : ∀ t∈D, Inline (f t))
    (ht : t∈D) (ho : Sundman.ordinary (f t)) : Inline (deriv f t) := by
  have hv := ((H.laws _ ht).regular ho).2.1.hasDerivAt
  apply HasDerivAt.unique _ hv
  apply (Ejection.Frame.three_rate φ hv).congr_of_eventuallyEq
  filter_upwards [H.isOpen.mem_nhds ht] with u hu
  exact (ha u hu).symm

end Fork

end ThreeBody.Space.Tidal.LongRange.Impact
