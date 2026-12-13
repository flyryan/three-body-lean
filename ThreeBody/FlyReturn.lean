module

public import ThreeBody.FlySlope

/-! # An escaping tail with no protected momentum must return to a short base -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Escape.Lift
variable {T S t r a b c d e k u : ℝ}

variable {z w : ℝ → Phase} {p q : Phase} {L R A B C δ : ℝ}

namespace Future
variable (Z : Future z) (G : Leaving (z 0))
include Z G

lemma short_or_secure (hB : 1 ≤ B) (hS : 0 ≤ S) (hy : 320000*B ≤ height (z S)) :
    ∃ t ∈ Icc S (S+17000*B), secure (z t) ∨ B*length (z t) ≤ 1/8 := by
  by_contra! h
  let T := S + 17000*B
  have hT : S ≤ T := by unfold T; linarith only [hB]
  have H := Z.part T
  have hi {t} (ht : t ∈ Icc S T) : t ∈ Icc 0 T := ⟨hS.trans ht.1,ht.2⟩
  have hh (t) (ht : t ∈ Icc S T) : 320000*B ≤ height (z t) := by
    refine hy.trans ?_
    apply Escape.increasing (f := height ∘ z) ht.1
    intro r hr
    have he := hi (show r ∈ Icc S T from ⟨hr.1,hr.2.trans ht.2⟩)
    exact ⟨_,H.dheight he,mul_nonneg (length_nn _) (le_trans (by norm_num) (H.stay G he).1)⟩
  have hm : slope (z T) + T/100 ≤ slope (z S) + S/100 := by
    apply Escape.decreasing (f := fun t => slope (z t) + t/100) hT
    intro t ht
    obtain ⟨hj,hl⟩ := h _ ht
    have hp := pos_of_mul_pos_right (lt_trans (by norm_num : (0:ℝ) < 1/8) hl)
      (by linarith only [hB])
    obtain ⟨b,hb,hb'⟩ := H.slope_falls G (hi ht) hp (low_spin hB (hh _ ht) hj hl.le)
    exact ⟨_,hb.add ((hasDerivAt_id' t).div_const _),by linarith only [hb']⟩
  have hw (t) (ht : t ∈ Icc S T) :=
    abs_le.mp (H.slope_limited G (hi ht) hB (h _ ht).2.le)
  have h₀ := (hw S (left_mem_Icc.mpr hT)).2
  have h₁ := (hw T (right_mem_Icc.mpr hT)).1
  unfold T at hm h₁
  linarith only [hB,hm,h₀,h₁]

theorem visits (hB : 1 ≤ B) (hJ : ∀ t ≥ 0, ¬ secure (z t)) (R : ℝ) :
    ∃ t ≥ 0, R ≤ height (z t) ∧ B*length (z t) ≤ 1/8 := by
  obtain ⟨S,hS,hi⟩ := ((eventually_ge_atTop 0).and
    ((Z.diverges G).eventually (eventually_ge_atTop (max R (320000*B))))).exists
  obtain ⟨t,ht,hh⟩ := Z.short_or_secure G hB hS ((le_max_right _ _).trans hi)
  have hp := hS.trans ht.1
  refine ⟨t,hp,?_,hh.resolve_left (hJ _ hp)⟩
  refine ((le_max_left _ _).trans hi).trans ?_
  apply Escape.increasing (f := height ∘ z) ht.1
  intro r hr
  have hb : r ∈ Icc 0 t := ⟨hS.trans hr.1,hr.2⟩
  exact ⟨_,(Z.part t).dheight hb,mul_nonneg (length_nn _)
    (le_trans (by norm_num) ((Z.part t).stay G hb).1)⟩

end Future

end ThreeBody.Release.Escape.Lift
