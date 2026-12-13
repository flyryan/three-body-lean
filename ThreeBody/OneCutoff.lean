module

public import ThreeBody.LineSpacing

/-! # One sharp radial threshold for every ordinary labeled first alignment -/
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

theorem one_boundary (A : Axes E) (hh : 0 < h) (hs : Hill.positive s) (hl : OnLine s)
    (ha : 0 < a) (hb : 0 < b) (hu : a • s ∈ outline E M h) (hv : b • s ∈ outline E M h) :
    a = b := by
  obtain ⟨j,hj⟩ := has_middle hl
  have he := spacing_injective A hh hu hv (between_scale hj a) (between_scale hj b)
    ((spacing_scale j _ ha).trans (spacing_scale j _ hb).symm)
  exact mul_right_cancel₀ hs.1.ne' (congrArg Prod.fst he)

theorem normalized_cutoff (A : Axes E) (hh : 0 < h) (hs : Hill.positive s) (hl : OnLine s)
    (he : Hill.potential M s = h) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ a^2 * Spread.margin M ≤ 1 ∧ a • s ∈ outline E M h ∧
      ∀ r : ℝ, 0 ≤ r → (r • s ∈ possible E M h ↔ r < a) ∧
        (r • s ∈ closure (possible E M h) ↔ r ≤ a) := by
  obtain ⟨a,ha,hb,hu,_⟩ := first_exit A hh hs hl he
  have hh' := hu
  rw [outline_eq A M hh] at hh'
  exact ⟨a,ha,hb,Spread.fraction hh hs he ha hh'.1,
    single_cutoff A hh hs hl he (fun r hr hw => one_boundary A hh hs hl hr ha hw hu)⟩

/-- The input distances need no special normalization. All three are strictly
positive. A scale of zero uses the simultaneous-collision convention. -/
structure Cutoff (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (M : Masses) (h : ℝ) (s : Triple) (a : ℝ) : Prop where
  pos : 0 < a
  upper : a < Hill.potential M s / h
  bound : (a / (Hill.potential M s / h))^2 * Spread.margin M ≤ 1
  boundary : a • s ∈ outline E M h
  inside : ∀ r : ℝ, 0 ≤ r → (r • s ∈ possible E M h ↔ r < a)
  limit : ∀ r : ℝ, 0 ≤ r → (r • s ∈ closure (possible E M h) ↔ r ≤ a)

theorem one_cutoff (A : Axes E) (M : Masses) (hh : 0 < h)
    (hs : Hill.positive s) (hl : OnLine s) :
    ∃! a : ℝ, Cutoff E M h s a := by
  let c := Hill.potential M s / h
  have hp := potential_pos M hs
  have hc : 0 < c := div_pos hp hh
  have he : Hill.potential M (c • s) = h := by rw [scaled_potential,div_div_cancel₀ hp.ne']
  obtain ⟨a,ha,hb,hk,hu,hg⟩ := normalized_cutoff A hh (scaled_positive hs hc) (scaled_line hl c) he
  rw [smul_smul] at hu
  have hw (r : ℝ) (hr : 0 ≤ r) := hg (r / c) (div_nonneg hr hc.le)
  simp only [smul_smul,div_mul_cancel₀ _ hc.ne',div_lt_iff₀ hc,div_le_iff₀ hc] at hw
  have hd := mul_pos ha hc
  refine ⟨a*c,⟨hd,?_,?_,hu,fun r hr => (hw r hr).1,fun r hr => (hw r hr).2⟩,?_⟩
  · exact mul_lt_of_lt_one_left hc hb
  · change (a*c/c)^2 * Spread.margin M ≤ 1
    rwa [mul_div_cancel_right₀ _ hc.ne']
  exact fun b h => one_boundary A hh hs hl h.pos hd h.boundary hu

theorem Cutoff.unique_launch (H : Cutoff E M h s a) (hr : 0 ≤ r) :
    (∃! X : Domain E M h, firstMap X = r • s) ↔ r < a := by
  rw [← H.inside r hr]
  constructor
  · exact fun h => h.exists
  rintro ⟨X,hX⟩
  exact ⟨X,hX,fun _ hy => firstMap_injective M h (hy.trans hX.symm)⟩

end Edge

end ThreeBody.Release
