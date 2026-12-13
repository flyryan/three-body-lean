module

public import ThreeBody.ObliqueFall

/-! # Matching two binary infalls by their common gap -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

namespace Fall
variable {Q : Track} (N : Fall P s K Tmax)
include N

lemma range_gap : P.a '' Icc 0 P.T = Icc 0 1 := by
  rw [ContinuousOn.image_Icc_of_antitoneOn N.time.le N.ac N.anti.antitoneOn,
    N.binary,N.unit]

/-- No finite velocity is required at the binary, nor a positive speed at release. -/
theorem sync (B : Fall Q s K Tmax) : ∃ F : ℝ → ℝ, Sync P Q F := by
  have hm (x : ℝ) (hx : x ∈ Icc 0 P.T) : ∃ y ∈ Icc 0 Q.T, Q.a y = P.a x := by
    change P.a x ∈ Q.a '' Icc 0 Q.T
    rw [B.range_gap,← N.range_gap]
    exact mem_image_of_mem _ hx
  choose! F hf he using hm
  have hc : ContinuousOn F (Icc 0 P.T) := by
    refine continuousOn_iff_isClosed.mpr ?_
    intro V hV
    have hv := ((isCompact_Icc (a := (0:ℝ)) (b := Q.T)).inter_right hV).image_of_continuousOn
      (B.ac.mono inter_subset_left)
    refine ⟨_,N.ac.preimage_isClosed_of_isClosed isClosed_Icc hv.isClosed,?_⟩
    ext x
    constructor
    · rintro ⟨hx,ht⟩
      exact ⟨⟨ht,F x,⟨hf x ht,hx⟩,he x ht⟩,ht⟩
    · rintro ⟨⟨ht,y,⟨hy,hV'⟩,hyx⟩,_⟩
      have hyf := B.anti.injOn hy (hf x ht) (hyx.trans (he x ht).symm)
      exact ⟨show F x ∈ V from hyf ▸ hV',ht⟩
  have h₀ := left_mem_Icc.mpr N.time.le
  have h₁ := left_mem_Icc.mpr B.time.le
  have hi (x : ℝ) (hx : x ∈ Ioo 0 P.T) : F x ∈ Ioo 0 Q.T := by
    have ht := Ioo_subset_Icc_self hx
    have heq := he x ht
    have h := N.smallGap _ hx
    obtain ⟨hlo,hhi⟩ := hf x ht
    constructor
    · exact hlo.lt_of_ne (by
        intro h'
        rw [← h',B.unit] at heq
        exact h.2.ne heq.symm)
    · exact hhi.lt_of_ne (by
        intro h'
        rw [h',B.binary] at heq
        exact h.1.ne heq)
  refine ⟨F,hc,B.anti.injOn (hf _ h₀) h₁ ?_,B.anti.injOn (hf _ N.last) B.last ?_,hi,he,?_⟩
  · rw [he _ h₀,N.unit,B.unit]
  · rw [he _ N.last,N.binary,B.binary]
  intro x hx
  have hmem := Icc_mem_nhds hx.1 hx.2
  have hcomp : Q.a ∘ F =ᶠ[𝓝 x] P.a := by
    filter_upwards [hmem] with y hy
    exact he y hy
  have h := HasDerivAt.of_comp_left (hc.continuousAt hmem) (B.da _ (hi x hx))
    (N.da x hx) (neg_ne_zero.mpr (B.inward _ (hi x hx)).ne') hcomp
  simpa only [neg_div_neg_eq] using h

end Fall

end ThreeBody.Release.Oblique
