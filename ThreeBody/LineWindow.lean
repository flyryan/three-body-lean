module

public import ThreeBody.LineRadius

/-! # A complete description on rays with a single boundary intersection -/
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

theorem radial_window (A : Axes E) (hh : 0 < h) (hs : Hill.positive s) (hl : OnLine s)
    (he : Hill.potential M s = h) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ b < 1 ∧ b^2 * Spread.margin M ≤ 1 ∧
      a • s ∈ outline E M h ∧ b • s ∈ outline E M h ∧
      (∀ r ∈ Ico 0 a, ∃! X : Domain E M h, firstMap X = r • s) ∧
      (∀ r > b, r • s ∉ closure (possible E M h)) := by
  obtain ⟨a,ha,hu,hw,hsmall⟩ := first_exit A hh hs hl he
  rw [outline_eq A M hh] at hw
  let good := {r : ℝ | r ∈ Icc a 1 ∧ r • s ∈ closure (possible E M h)}
  have hc : Continuous (fun r : ℝ => r • s) := by fun_prop
  have hk : IsCompact good :=
    isCompact_Icc.inter_right (isClosed_closure.preimage hc)
  have hm : a ∈ good := ⟨left_mem_Icc.mpr hu.le,hw.1⟩
  obtain ⟨b,hb,hmax⟩ := hk.exists_isMaxOn ⟨_,hm⟩ continuousOn_id
  have hp := ha.trans_le hb.1.1
  have hb' := radius_lt_one hh hs he hp hb.2
  have hn (r) (hr : b < r) (ht : r • s ∈ closure (possible E M h)) : False := by
    have h₁ := radius_lt_one hh hs he (hp.trans hr) ht
    exact hr.not_ge (hmax (a := r) ⟨⟨hb.1.1.trans hr.le,h₁.le⟩,ht⟩)
  rw [outline_eq A M hh]
  refine ⟨a,b,ha,hb.1.1,hb',Spread.fraction hh hs he hp hb.2,hw,⟨hb.2,?_⟩,hsmall,hn⟩
  intro hgood
  have ht := (ray_near hs hl hp.le hgood).filter_mono (nhdsWithin_le_nhds (s := Ioi b))
  obtain ⟨u,h₁,h₂⟩ := (ht.and self_mem_nhdsWithin).exists
  exact hn u h₂ (subset_closure (h₁ (hp.le.trans (le_of_lt h₂))))

/-- Every ratio of three positive collinear distances occurs on the
boundary arc for the specified middle body. This only asserts existence. -/
theorem arc_hits_direction (A : Axes E) (M : Masses) (hh : 0 < h)
    (j : Middle) (hs : Hill.positive s) (hl : between j s) :
    ∃ r : ℝ, 0 < r ∧ ∃ u, arc A M hh j u = r • s := by
  have hon : OnLine s := by
    cases j <;> simp only [between] at hl <;> unfold OnLine <;> tauto
  have hx := potential_pos M hs
  let c := Hill.potential M s / h
  have hc : 0 < c := div_pos hx hh
  have he : Hill.potential M (c • s) = h := by rw [scaled_potential,div_div_cancel₀ hx.ne']
  obtain ⟨a,ha,_,hw,_⟩ := first_exit A hh (scaled_positive hs hc) (scaled_line hon c) he
  rw [smul_smul] at hw
  refine ⟨a*c,mul_pos ha hc,(on_arc A M hh j _).mpr ⟨hw,?_⟩⟩
  cases j <;> simp only [between,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,← mul_add] at hl ⊢ <;>
    rw [hl]

theorem single_cutoff (A : Axes E) (hh : 0 < h) (hs : Hill.positive s) (hl : OnLine s)
    (he : Hill.potential M s = h) {a : ℝ}
    (hu : ∀ r : ℝ, 0 < r → r • s ∈ outline E M h → r = a) :
    a • s ∈ outline E M h ∧
      ∀ r : ℝ, 0 ≤ r → (r • s ∈ possible E M h ↔ r < a) ∧
        (r • s ∈ closure (possible E M h) ↔ r ≤ a) := by
  obtain ⟨b,c,hb,hle,_,_,h₁,h₂,hi,ho⟩ := radial_window A hh hs hl he
  have he₁ := hu b hb h₁
  have he₂ := hu c (hb.trans_le hle) h₂
  subst b c
  refine ⟨h₁,fun r hr => ?_⟩
  rw [outline_eq A M hh] at h₁
  rcases lt_trichotomy r a with h|h|h
  · have hm : r • s ∈ possible E M _ := (hi r ⟨hr,h⟩).exists
    exact ⟨iff_of_true hm h,iff_of_true (subset_closure hm) h.le⟩
  · subst r
    exact ⟨iff_of_false h₁.2 (lt_irrefl _),iff_of_true h₁.1 le_rfl⟩
  exact ⟨iff_of_false (fun h' => ho r h (subset_closure h')) h.not_gt,iff_of_false (ho r h) h.not_ge⟩

end Edge

end ThreeBody.Release
