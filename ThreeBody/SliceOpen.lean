module

public import ThreeBody.SliceShape

/-! # Invariance of domain on open portions of the release disk -/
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

variable [CompleteSpace E]

def plane (A : Axes E) (M : Masses) (hh : 0 < h) : ℂ ≃ₜ Domain E M h :=
  ((IsEmbedding.of_comp_iff (first_embedding M h)).mp (chart_arrival A M hh)).toHomeomorphOfSurjective
    (A.chart_onto M hh)

open OpenPartialHomeomorph

theorem local_plane {D : Type*} [TopologicalSpace D] (e : ℂ ≃ₜ D)
    {U : Set D} (hu : IsOpen U) {f : U → D} (hf : Continuous f) (hi : Function.Injective f) :
    IsOpenMap f := by
  intro V hv
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  let W := Subtype.val '' V
  have hw : IsOpen W := hu.isOpenMap_subtype_val _ hv
  have ha : e.symm x.val ∈ e ⁻¹' W := by
    rw [mem_preimage,e.apply_symm_apply]
    exact ⟨x,hx,rfl⟩
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp (hw.preimage e.continuous) _ ha
  let B := univBall (e.symm x.val) r
  have hs (z : ℂ) : z ∈ B.source := by simp [B]
  have ht (z : ℂ) : e (B z) ∈ W := by
    apply hb
    have hl := B.map_source (hs z)
    rwa [show B.target = ball (e.symm x.val) r from univBall_target _ hr] at hl
  let g : ℂ → U := fun z => ⟨e (B z),by
    obtain ⟨y,_,hy⟩ := ht z
    rw [← hy]
    exact y.property⟩
  have hv' (z : ℂ) : g z ∈ V := by
    obtain ⟨y,h,hy⟩ := ht z
    exact (show y = g z from Subtype.ext hy) ▸ h
  have hc : Continuous g := (e.continuous.comp (continuous_univBall _ _)).subtype_mk _
  have hg : Function.Injective g := fun z w he =>
    B.injOn (hs z) (hs w) (e.injective (congrArg Subtype.val he))
  have ho := PlaneMap.plane_open (e.symm.continuous.comp (hf.comp hc))
    (e.symm.injective.comp (hi.comp hg))
  have hmap : IsOpen (Set.range (e.symm ∘ f ∘ g)) := ho.isOpen_range
  have hm := hmap.preimage e.symm.continuous
  have hx₀ : g 0 = x := by
    apply Subtype.ext
    change e (univBall (e.symm x.val) r 0) = x.val
    rw [univBall_apply_zero,e.apply_symm_apply]
  apply mem_of_superset (hm.mem_nhds (x := f x) ⟨0,by simp only [Function.comp_apply,hx₀]⟩)
  rintro y ⟨z,hz⟩
  exact ⟨g z,hv' z,e.symm.injective hz⟩

namespace Family
open Hill

lemma active_open (M : Masses) (h I : ℝ) : IsOpen (active M h I E) := by
  have hc : Continuous (inertia M) := by unfold inertia;fun_prop
  exact isOpen_lt (hc.comp (firstMap_continuous M h)) continuous_const

theorem shape_open (P : Family E M h) (A : Axes E) (hh : 0 < h) (I : ℝ) :
    IsOpenMap (P.shape hh I) :=
  local_plane (plane A M hh) (active_open M h I)
    (P.shape_cont hh I) (P.shape_injective hh I)

end Family

end Slice

end ThreeBody.Release
