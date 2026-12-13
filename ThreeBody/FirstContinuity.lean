module

public import ThreeBody.Landing
public import ThreeBody.DistanceFrame

/-! # Continuity of the brake-to-syzygy map for every positive mass triple, including the origin -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

omit [InnerProductSpace ℝ E] in
lemma distances_cont : Continuous (distances (E := E)) := by
  unfold distances leftGap rightGap
  fun_prop

omit [InnerProductSpace ℝ E] in
lemma SameDistances.binding (h : SameDistances Q V) (M : Masses) :
    M.binding Q = M.binding V := by
  unfold Masses.binding
  unfold SameDistances leftGap rightGap at h
  rw [h.1,h.2.1,h.2.2]

lemma SameDistances.rank (h : SameDistances Q V) : triangle Q ↔ triangle V := by
  obtain ⟨U,b,hb⟩ := h.placement
  rw [← hb,place_rank]

/-- Use the ordinary topology on labeled lengths. -/
instance (M : Masses) (h : ℝ) : TopologicalSpace (Domain E M h) := by
  unfold Domain
  infer_instance

lemma val_cont (M : Masses) (h : ℝ) : Continuous (fun X : Domain E M h => X.val) :=
  continuous_subtype_val

variable {h : ℝ} [CompleteSpace E]

theorem firstMap_of (hq : triangle Q) (X : Domain E M h) (he : X.val = distances Q) :
    firstMap X = distances (landing M Q) := by
  obtain ⟨p,w,hp,H,hl⟩ := landing_spec M hq
  obtain ⟨Y,_,hy,hd⟩ := X.property
  have hh := (distances_eq.mp (hd.trans he)).binding M
  exact (firstMap_iff X _).mpr
    ⟨_,p,w,H,by rw [hp,← hh,hy],by rw [hp,he],congrArg distances hl⟩

theorem firstMap_frame (Z : Axes E) (X : Domain E M h) :
    firstMap X = distances (landing M (Z.render X.val)) := by
  obtain ⟨Q,hq,_,hd⟩ := X.property
  refine firstMap_of ?_ X ?_
  · rw [← hd];exact (Z.actual hq).rank.mpr hq
  rw [← hd];exact distances_eq.mpr (Z.actual hq).symm

theorem firstMap_continuous (M : Masses) (h : ℝ) :
    Continuous (firstMap (E := E) (M := M) (h := h)) := by
  apply continuous_iff_continuousAt.mpr
  intro X
  obtain ⟨Q,hq,_,hd⟩ := X.property
  obtain ⟨Z⟩ := axes_of_triangle hq
  have hz : ContinuousAt Z.render X.val := by rw [← hd];exact Z.continuous hq
  have ha : triangle (Z.render X.val) := by rw [← hd];exact (Z.actual hq).rank.mpr hq
  have hc : ContinuousAt (fun Y : Domain E M h => Z.render Y.val) X :=
    hz.comp (val_cont M h).continuousAt
  rw [show (firstMap (E := E) (M := M) (h := h)) =
    (fun Y => distances (landing M (Z.render Y.val))) from funext (firstMap_frame Z)]
  have hL := (landing_continuous M ha).tendsto.comp hc.tendsto
  exact (distances_cont.tendsto _).comp hL

end ThreeBody.Release
