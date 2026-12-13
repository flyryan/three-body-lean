module

public import ThreeBody.BoundaryArcs

/-! # The first and last boundary scales along every ordinary lineup direction -/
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

namespace Edge
open Metric Topology
variable {ι : Type*} {L : Filter ι} {s u : Triple} {X : Domain E M h}

variable [ProperSpace E] {A : Axes E}

open Hill

lemma ray_near (hs : Hill.positive s) (hl : OnLine s)
    (ha : 0 ≤ a) (hx : a • s ∈ possible E M h) :
    ∀ᶠ r : ℝ in 𝓝 a, 0 ≤ r → r • s ∈ possible E M h := by
  have hm (r : ℝ) : |r| • s ∈ lineSet :=
    ⟨scaled_line hl _,mul_nonneg (abs_nonneg r) hs.1.le,
      mul_nonneg (abs_nonneg r) hs.2.1.le,mul_nonneg (abs_nonneg r) hs.2.2.le⟩
  let f (r : ℝ) : lineSet := ⟨_,hm r⟩
  have hcont : Continuous f := (continuous_id.abs.smul continuous_const).subtype_mk _
  obtain ⟨X,hX⟩ := hx
  have he : lineMap X = f a := Subtype.ext (hX.trans (by simp [f,abs_of_nonneg ha]))
  have h₀ := (open_embedding (E := E) M h).isOpen_range.mem_nhds ⟨X,he⟩
  filter_upwards [(hcont.tendsto a).eventually h₀] with r hr h
  obtain ⟨Y,hY⟩ := hr
  exact ⟨Y,(congrArg Subtype.val hY).trans (by simp [f,abs_of_nonneg h])⟩

lemma radius_lt_one (hh : 0 < h) (hs : Hill.positive s) (he : Hill.potential M s = h)
    (ha : 0 < a) (hx : a • s ∈ closure (possible E M h)) : a < 1 := by
  have hw := Spread.fraction hh hs he ha hx
  have hp := (lt_mul_of_one_lt_right (pow_pos ha 2) (Spread.margin_gt M)).trans_le hw
  nlinarith only [hp,sq_nonneg (a-1)]

theorem first_exit (A : Axes E) (hh : 0 < h) (hs : Hill.positive s) (hl : OnLine s)
    (he : Hill.potential M s = h) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ a • s ∈ outline E M h ∧
      ∀ r ∈ Ico 0 a, ∃! X : Domain E M h, firstMap X = r • s := by
  let miss := {r : ℝ | r ∈ Icc 0 1 ∧ r • s ∉ possible E M h}
  have hc : IsClosed miss := by
    rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro a ha
    by_cases ham : a ∈ Icc (0:ℝ) 1
    · have hh' : a • s ∈ possible E M h := by
        by_contra hn
        exact ha ⟨ham,hn⟩
      filter_upwards [ray_near hs hl ham.1 hh'] with b hb
      exact fun h => h.2 (hb h.1.1)
    exact mem_of_superset (isClosed_Icc.isOpen_compl.mem_nhds ham) (fun _ h hm => h hm.1)
  have h₁ : 1 ∈ miss :=
    ⟨right_mem_Icc.mpr zero_le_one,fun h => lt_irrefl 1
      (radius_lt_one hh hs he one_pos (subset_closure h))⟩
  have hk := isCompact_Icc.of_isClosed_subset hc (show miss ⊆ Icc 0 1 from fun _ h => h.1)
  obtain ⟨a,ha,hm⟩ := hk.exists_isMinOn ⟨1,h₁⟩ continuousOn_id
  have hp : 0 < a := ha.1.1.lt_of_ne fun h => ha.2 (by
    rw [← h,zero_smul];exact ⟨_,origin_hit A M hh⟩)
  have hsmall (r) (hr : r ∈ Ico 0 a) : r • s ∈ possible E M h := by
    by_contra hn
    exact hr.2.not_ge (hm (a := r) ⟨⟨hr.1,hr.2.le.trans ha.1.2⟩,hn⟩)
  have hw : a • s ∈ closure (possible E M h) := by
    have ht : Continuous (fun r : ℝ => r • s) := by fun_prop
    apply isClosed_closure.mem_of_tendsto
      ((ht.tendsto a).mono_left (nhdsWithin_le_nhds (s := Iio a)))
    filter_upwards [Ico_mem_nhdsLT hp] with r hr
    exact subset_closure (hsmall r hr)
  rw [outline_eq A M hh]
  refine ⟨a,hp,radius_lt_one hh hs he hp hw,⟨hw,ha.2⟩,?_⟩
  intro r hr
  obtain ⟨X,hX⟩ := hsmall r hr
  exact ⟨X,hX,fun _ hy => firstMap_injective M h (hy.trans hX.symm)⟩

end Edge

end ThreeBody.Release
