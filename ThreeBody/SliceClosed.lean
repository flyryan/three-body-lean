module

public import ThreeBody.SliceCompact

/-! # The selected shapes form a closed set -/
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

open Hill Binary

def target (I : ℝ) (Y : Domain E M h) := toLevel M I Y.val

lemma target_cont (M : Masses) (h I : ℝ) : Continuous (target (E := E) (M := M) (h := h) I) := by
  have hc : Continuous (inertia M) := by unfold inertia;fun_prop
  exact ((continuous_const.div (hc.comp (val_cont M h)) (fun X =>
    (inertia_pos M ((real_data X).1.ordinary M)).ne')).sqrt).smul (val_cont M h)

lemma target_real (hi : 0 < I) (Y : Domain E M h) : genuine E (target I Y) :=
  (real_data Y).1.scale (sqrt_pos_of_pos (div_pos hi
    (inertia_pos M ((real_data Y).1.ordinary M))))

lemma target_normal (hi : 0 < I) (hh : 0 < h) (Y : Domain E M h) :
    normalize M h (target I Y) = Y.val := by
  have hp := sqrt_pos_of_pos (div_pos hi (inertia_pos M ((real_data Y).1.ordinary M)))
  unfold target toLevel normalize
  rw [scaled_potential,(real_data Y).2,smul_smul]
  have he : h / √(I / inertia M Y.val) / h * √(I / inertia M Y.val) = 1 := by field_simp
  rw [he,one_smul]

namespace Family
variable [ProperSpace E] (P : Family E M h)

lemma cover_near (hh : 0 < h) (hi : 0 < I) (hy : I < inertia M Y.val)
    (hc : Y ∈ closure (range (P.shape hh I))) :
    target I Y ∈ range (P.atLevel hh I) := by
  let a := areaSq (target I Y)/2
  let b := ‖target I Y‖+1
  have ha : 0 < a := half_pos (target_real hi Y).area
  let K := pool E M h a (diameterCap M h b)
  have hk : IsCompact K := pool_compact M h ha _
  have he : IsClosed ((P.atLevel hh I) '' K) := (hk.image (P.level_cont hh I)).isClosed
  refine image_subset_range (P.atLevel hh I) K ?_
  have := mem_closure_iff_nhdsWithin_neBot.mp hc
  have ht := (target_cont (E := E) M h I).tendsto Y
  have hv : Continuous (inertia M) := by unfold inertia;fun_prop
  have hf : ∀ᶠ Z : Domain E M h in 𝓝 Y, a < areaSq (target I Z) :=
    (Binary.area_cont.tendsto _ |>.comp ht).eventually
      (lt_mem_nhds (half_lt_self (target_real hi Y).area))
  have hg : ∀ᶠ Z : Domain E M h in 𝓝 Y, ‖target I Z‖ < b :=
    ht.norm.eventually (gt_mem_nhds (lt_add_one _))
  have hd : ∀ᶠ Z : Domain E M h in 𝓝 Y, I < inertia M Z.val :=
    ((hv.comp (val_cont M h)).tendsto Y).eventually (lt_mem_nhds hy)
  apply he.mem_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := range (P.shape hh I))))
  filter_upwards [self_mem_nhdsWithin,hf.filter_mono nhdsWithin_le_nhds,
    hg.filter_mono nhdsWithin_le_nhds,hd.filter_mono nhdsWithin_le_nhds] with Z hz h₁ h₂ h₃
  obtain ⟨X,rfl⟩ := hz
  have hw : target I (P.shape hh I X) = P.atLevel hh I X.val :=
    (P.shape_moving hh I X ((P.shape_iff hh I X).mp h₃)).2
  rw [hw] at h₁ h₂ ⊢
  exact ⟨X.val,P.bounded_source hh h₁.le h₂.le,rfl⟩

theorem shape_closed (hh : 0 < h) (hi : 0 < I) :
    IsClosed (range (P.shape hh I)) := by
  apply isClosed_of_closure_subset
  intro Y hY
  rcases le_or_gt (inertia M Y.val) I with h₁|h₁
  · have hy : Y ∈ active M h I E := (P.inside Y).trans_le h₁
    exact ⟨⟨Y,hy⟩,P.shape_still hh I _ h₁⟩
  obtain ⟨X,hx⟩ := P.cover_near hh hi h₁ hY
  have ha : X ∈ active M h I E := (P.genuine_level hh).mp (hx.symm ▸ target_real hi Y)
  refine ⟨⟨X,ha⟩,Subtype.ext ?_⟩
  change normalize M h (P.atLevel hh I X) = Y.val
  rw [hx,target_normal hi hh]

end Family

end Slice

end ThreeBody.Release
