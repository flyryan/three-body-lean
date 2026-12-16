module

public import ThreeBody.SpaceRarityDetect

/-! # Reading the side of a transition from an enclosed zero -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc.Slice.Patch
open Set
variable {A K T D : Band} {k t a b : ℝ} {p : Patch}

lemma detected {s : Bool} (hk : k∈window) (hk' : K.contains k)
    (hp : p.detects K s=true) :
    ∃ t∈core, target s k t=0 ∧ (p.residual K).contains (U k t) := by
  simp only [detects,Bool.and_eq_true,decide_eq_true_eq] at hp
  obtain ⟨⟨⟨⟨⟨⟨⟨ht,hc⟩,hw⟩,hl⟩,gl⟩,hr⟩,gr⟩,hs⟩ := hp
  let T := p.time
  have hi : Icc (value T.lo) (value T.hi) ⊆ core :=
    fun t j => central_ok ((limits T t).mpr j) hc
  have hd := monotone.monotone ht
  obtain ⟨x₁,x₂⟩ := Slice.span ht
  have hf := crossing
    (observe_ok s (in_core hk (central_ok x₁ hc)).toZone hl gl (pin _) (Band.mul hk' (pin _)))
    (observe_ok s (in_core hk (central_ok x₂ hc)).toZone hr gr (pin _) (Band.mul hk' (pin _))) hs
  have h₀ := (target_cont s hk).mono hi
  have hm : 0∈target s k '' Icc (value T.lo) (value T.hi) := by
    rcases hf with ⟨l,r⟩|⟨l,r⟩
    · exact intermediate_value_Icc' hd h₀ ⟨r.le,l.le⟩
    exact intermediate_value_Icc hd h₀ ⟨l.le,r.le⟩
  obtain ⟨u,hu,he⟩ := hm
  have hx := (limits T _).mpr hu
  exact ⟨u,hi hu,he,rock_ok hw (in_core hk (hi hu)).toZone hx (Band.mul hk' hx)⟩

lemma marker_bracket (hk : k∈window) (hk' : K.contains k)
    (hp : p.detects K false=true) : (p.residual K).contains (atMarker k) := by
  obtain ⟨t,ht,he,hh⟩ := detected hk hk' hp
  have hm : t=marker k := slide_unique ⟨in_core hk ht,he⟩ (marker_spec hk).2
  rw [hm] at hh
  exact hh

lemma fold_left (h : Fold b) (hk : k∈window) (hk' : K.contains k)
    (hp : p.detects K true=true) (hr : (p.residual K).below=true) : k<b := by
  obtain ⟨t,ht,_,hh⟩ := detected hk hk' hp
  exact (h.before hk).mp ⟨t,ht,upper hh hr⟩

lemma fold_right (h : Fold b) (hk : k∈window) (hk' : K.contains k)
    (hp : p.detects K true=true) (hr : (p.residual K).above=true) : b<k := by
  obtain ⟨t,ht,he,hh⟩ := detected hk hk' hp
  exact (h.after hk).mp (critical_positive hk ht he (lower hh hr))

end Arc.Slice.Patch

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
