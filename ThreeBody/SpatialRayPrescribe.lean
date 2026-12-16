module

public import ThreeBody.SpatialRayShift

/-! # Free choice of collision ray, exterior state and energy -/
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

lemma prescribe (M : Masses) (e : ℝ) (hx : 0 < ‖x‖) (y : E) (hd : ‖d‖=1) :
    ∃ D f, Sight M e D f 0 d ∧ jacobi M f 0=x ∧ deriv (jacobi M f) 0=y := by
  have hp := add_pos M.h₂ M.h₃
  have ht := M.total_pos
  obtain ⟨D,f,H⟩ := binary₂ M e (x,0,0) 0 (((M.m₂+M.m₃)/M.total) • y) d
    rfl (norm_pos_iff.mp hx).symm hd
  have hj := H.data
  refine ⟨D,f,⟨⟨H.flight,H.flight.origin,?_⟩,hd,hj.ray⟩,?_,?_⟩
  · simp [lengthAt,Detection.innerRadius,hj.position,pair]
  · simp [jacobi,hj.position,Flyout.offset,pair]
  have hh := (hj.spectator.sub hj.center).const_smul (M.total/(M.m₂+M.m₃))
  rw [sub_zero,smul_smul,show M.total/(M.m₂+M.m₃)*((M.m₂+M.m₃)/M.total)=1 by
    field_simp,one_smul] at hh
  unfold jacobi
  simp only [Ejection.centered_offset]
  exact hh.deriv

lemma before (H : Flight M e D f) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ u ∈ Ico 0 t, u+(-t)∈D ∧ Sundman.ordinary (f (u+(-t))) := by
  have hu : ∀ᶠ u in 𝓝[≠] (0:ℝ), u ∈ D ∧ Sundman.ordinary (f u) :=
    (eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds
      (H.isOpen.mem_nhds H.origin))).and (H.laws 0 H.origin).isolated
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hu)
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht
  intro u hu
  have hh : u+(-t) < 0 := by linarith only [hu.2]
  apply hb _ hh.ne
  rw [Real.dist_eq,sub_zero,abs_of_neg hh]
  linarith only [ht.2,hu.1]

end Fork

end ThreeBody.Space.Tidal.LongRange.Impact
