module

public import ThreeBody.BrakeOpen
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-! # First lineups form an open disk and nearby data have nearby preimages -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

open Topology Metric
variable {h : ℝ} [CompleteSpace E]

/-- The first lineup distances give a homeomorphism from the fixed-energy
release domain onto their image, in the ordinary distance topology. -/
def brakeHomeo (M : Masses) (h : ℝ) :
    Domain E M h ≃ₜ Set.range (firstMap (E := E) (M := M) (h := h)) :=
  (first_embedding M h).toHomeomorph

theorem chart_arrival (A : Axes E) (M : Masses) (hh : 0 < h) :
    IsEmbedding (firstMap ∘ A.chart M hh) := by
  have hs : IsEmbedding (linePlane ∘ lineMap ∘ A.chart M hh) :=
    (PlaneMap.plane_embedding
      (linePlane.continuous.comp ((lineMap_continuous M h).comp (A.chart_continuous M hh)))
      (linePlane.injective.comp ((lineMap_injective M h).comp
        (A.chart_injective M hh)))).toIsEmbedding
  exact IsEmbedding.subtypeVal.comp ((IsEmbedding.of_comp_iff linePlane.isEmbedding).mp hs)

/-- Topological disk. Its outline in a particular drawing need not be round. -/
def openDisk (A : Axes E) (M : Masses) (hh : 0 < h) :
    ball (0 : ℂ) 1 ≃ₜ Set.range (firstMap (E := E) (M := M) (h := h)) :=
  Homeomorph.unitBall.symm.trans ((chart_arrival A M hh).toHomeomorph.trans
    (Homeomorph.setCongr ((A.chart_onto M hh).range_comp firstMap)))

theorem image_disk (A : Axes E) (M : Masses) (hh : 0 < h) :
    IsOpen (Set.range (lineMap (E := E) (M := M) (h := h))) ∧
    Nonempty (ball (0 : ℂ) 1 ≃ₜ Set.range (firstMap (E := E) (M := M) (h := h))) :=
  ⟨(open_embedding M h).isOpen_range,⟨openDisk A M hh⟩⟩

theorem nearby_unique (X : Domain E M h) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ lineSet, dist y (firstMap X) < δ →
      ∃! Y : Domain E M h, firstMap Y = y ∧ dist Y.val X.val < ε := by
  let U := (fun Y : Domain E M h => Y.val) ⁻¹' ball X.val ε
  have ho : IsOpen U := isOpen_ball.preimage (val_cont M h)
  obtain ⟨δ,hd,hi⟩ := Metric.isOpen_iff.mp (lineMap_open M h _ ho)
    (lineMap X) ⟨X,mem_ball_self he,rfl⟩
  refine ⟨δ,hd,?_⟩
  intro y hy hh
  have hm : (⟨y,hy⟩ : lineSet) ∈ ball (lineMap X) δ := mem_ball.mpr hh
  obtain ⟨Y,hY,hg⟩ := hi hm
  have hw : firstMap Y = y := congrArg Subtype.val hg
  exact ⟨Y,⟨hw,mem_ball.mp hY⟩,fun W hW => firstMap_injective M h (hW.1.trans hw.symm)⟩

end ThreeBody.Release
