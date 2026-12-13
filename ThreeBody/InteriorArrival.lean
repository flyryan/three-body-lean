module

public import ThreeBody.SliceCover

/-! # Existence of a physical release to any prescribed interior triangle -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {h d a b c k g : ℝ}

namespace Slice
open Metric Topology
variable {I J e : ℝ} {X Y : Domain E M h} {s z : Triple}

open Hill Family

theorem interior_record [ProperSpace E] (M : Masses) (hh : 0 < h) (ht : triangle Q)
    (hu : h < M.binding Q) :
    ∃ X : Domain E M h, ∃ t, SegmentTo M h X (distances Q) t := by
  obtain ⟨A⟩ := axes_of_triangle ht
  let P := family A M h
  have hg : genuine E (distances Q) := ⟨Q,ht,rfl⟩
  let Y : Domain E M h := ⟨normalize M h (distances Q),normalized hh hg⟩
  let I := inertia M (distances Q)
  have hi := inertia_pos M (hg.ordinary M)
  have hy : I < inertia M Y.val := by
    change I < inertia M ((M.binding Q / h) • distances Q)
    rw [scaled_inertia]
    exact lt_mul_of_one_lt_left hi (one_lt_pow₀ ((one_lt_div hh).mpr hu) (by norm_num))
  have hw := P.select_segment A hh hi Y hy
  rwa [show target I Y = distances Q from restore M hh (hg.ordinary M)] at hw

lemma place_drop (H : Drop M T q v) (R : E ≃ₗᵢ[ℝ] E) (a : E) :
    Drop M T (fun u => placeAt R a (q u)) (fun u => placeAt R 0 (v u)) := by
  refine ⟨H.time,by simp [H.rest,placeAt],
    fun u hu => (place_rank R a _).mpr (H.rank u hu),
    fun u hu => place_motion R a (H.speed u hu),?_⟩
  intro u hu
  rw [place_accel]
  exact place_motion R 0 (H.newton u hu)

theorem interior [ProperSpace E] (M : Masses) (hh : 0 < h) (ht : triangle Q)
    (hu : h < M.binding Q) :
    ∃ T : ℝ, ∃ q v : ℝ → Bodies E, Drop M T q v ∧ M.binding (q 0) = h ∧ q T = Q := by
  obtain ⟨X,T,H⟩ := interior_record M hh ht hu
  obtain ⟨q,v,K,hq,hT⟩ := H.motion
  obtain ⟨R,a,ha⟩ := (distances_eq.mp hT).placement
  exact ⟨T,_,_,place_drop K R a,((place_distances R a _).binding M).trans (data_binding hq),ha⟩

end Slice

end ThreeBody.Release
