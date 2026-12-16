module

public import ThreeBody.SpatialRayInline
public import ThreeBody.SpatialAxialWindow

/-! # Ordinary launches on a line realizing both signs of a collision -/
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
local notation "φ" => Ejection.Line.flip

lemma on_line (M : Masses) (e : ℝ) (hx : 0 < ‖x‖) (hd : ‖d‖=1)
    (h₁ : φ x=x) (h₂ : φ y=y) (h₃ : φ d=d) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ P V D f, MaximalFlight M P V D f ∧ Inline P ∧ Inline V ∧
      M.energyOf P V=e ∧ Sight M e D f t d ∧ jacobi M f t=x ∧ deriv (jacobi M f) t=y ∧
      ∀ u ∈ Ico 0 t, u∈D ∧ Sundman.ordinary (f u) := by
  obtain ⟨D,f,j,hx,hy,hi⟩ := inline_contact M e hx hd h₁ h₂ h₃
  filter_upwards [self_mem_nhdsWithin,before j.flight] with t ht hb
  have h : -t∈D ∧ Sundman.ordinary (f (-t)) := by simpa using hb 0 ⟨le_rfl,ht⟩
  obtain ⟨F,g,H,he,ht',hr,ha⟩ := date j.flight h.1 h.2
  rw [neg_neg] at ht' hr
  have hg := H.flight
  rw [he] at hg
  obtain ⟨k,hk,hv⟩ := transport j hg ht' hr
  refine ⟨_,_,F,g,H,hi _ h.1,inline_velocity j.flight hi h.1 h.2,he,k,hk.trans hx,hv.trans hy,?_⟩
  intro u hu
  obtain ⟨hu',ho⟩ := hb u hu
  obtain ⟨hf,hh⟩ := ha u hu'
  exact ⟨hf,by rw [hh];exact ho⟩

lemma recurrence (H : MaximalFlight M P V D f) (hp : Inline P) (hv : Inline V)
    (ho : Outcome D f) : Contacts f := by
  apply (fixed_iff (Ejection.journey H) ho).mpr
  refine ⟨pt 1,by norm_num,?_⟩
  filter_upwards [eventually_in ho] with u hu
  exact inline_moment (by simp) (axis_pair (Ejection.Line.fixed H hp hv hu))

end Fork

end ThreeBody.Space.Tidal.LongRange.Impact
