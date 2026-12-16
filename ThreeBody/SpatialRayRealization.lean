module

public import ThreeBody.SpatialRayPrescribe

/-! # An arbitrary binary state as the first collision of an ordinary launch -/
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

lemma transport (j : Sight M e D f 0 d)
    (H : Flight M e F g) (ht : t∈F) (he : g =ᶠ[𝓝 t] fun u => f (u+(-t))) :
    Sight M e F g t d ∧ jacobi M g t=jacobi M f 0 ∧
      deriv (jacobi M g) t=deriv (jacobi M f) 0 := by
  have hf : g t=f 0 := by simpa using he.eq_of_nhds
  have h₀ : lengthAt g t=0 := by simpa only [lengthAt,hf] using j.zero
  have hl := shifted_puncture t (-t)
  rw [add_neg_cancel] at hl
  refine ⟨⟨⟨H,ht,h₀⟩,j.unit,?_⟩,by rw [jacobi,jacobi,hf],?_⟩
  · apply (j.ray.comp hl).congr'
    filter_upwards [he.filter_mono nhdsWithin_le_nhds] with u hu
    simp only [Function.comp_apply,lengthAt,hu]
  have hr : jacobi M g =ᶠ[𝓝 t] fun u => jacobi M f (u+(-t)) := by
    filter_upwards [he] with u hu
    rw [jacobi,jacobi,hu]
  rw [hr.deriv.eq_of_nhds,deriv_comp_add_const,add_neg_cancel]

/-- Arbitrary contact data with a real energy. For every sufficiently
small positive date we can choose ordinary starting data so that the
prescribed collision is the first future contact of any pair. -/
theorem realize (M : Masses) (e : ℝ) (hx : 0 < ‖x‖) (y : E) (hd : ‖d‖=1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ P V D f, MaximalFlight M P V D f ∧ M.energyOf P V=e ∧
      Sight M e D f t d ∧ jacobi M f t=x ∧ deriv (jacobi M f) t=y ∧
      ∀ u ∈ Ico 0 t, u∈D ∧ Sundman.ordinary (f u) := by
  obtain ⟨D,f,j,hx,hy⟩ := prescribe M e hx y hd
  filter_upwards [self_mem_nhdsWithin,before j.flight] with t ht hb
  have h : -t∈D ∧ Sundman.ordinary (f (-t)) := by simpa using hb 0 ⟨le_rfl,ht⟩
  obtain ⟨F,g,H,he,ht',hr,ha⟩ := date j.flight h.1 h.2
  rw [neg_neg] at ht' hr
  have hg := H.flight
  rw [he] at hg
  obtain ⟨k,hk,hv⟩ := transport j hg ht' hr
  refine ⟨_,_,F,g,H,he,k,hk.trans hx,hv.trans hy,?_⟩
  intro u hu
  obtain ⟨hu',ho⟩ := hb u hu
  obtain ⟨hf,hh⟩ := ha u hu'
  exact ⟨hf,by rw [hh];exact ho⟩

end Fork

end ThreeBody.Space.Tidal.LongRange.Impact
