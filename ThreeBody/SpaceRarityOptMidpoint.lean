module

public import ThreeBody.SpaceRarityOptBend

/-! # Strict improvement between distinct maxima at a common level -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Opt
open Rarity.Arc Locator Set
variable {r w t d s u v k : ℝ}

lemma keep (hr : r∈Icc (94/100:ℝ) 1) (h : Hot t d)
    (hs : ∀ w : ℝ, 29/100≤w → w≤36/100 → 0≤secondForm r w t d) :
    ∀ s∈Icc r (1:ℝ), ∀ w : ℝ, 29/100≤w → w≤36/100 → 0≤secondForm s w t d := by
  intro s h₁ w hw hx
  exact (hs w hw hx).trans (sub_nonneg.mp
    (env_slope hr ⟨hr.1.trans h₁.1,h₁.2⟩ ⟨hw,hx⟩ h h₁.1).1)

lemma Site.limit (p : Site r t d) (b : Best k) : r≤summit k :=
  ((peak p.region.strip.curve).bound _ ⟨t,p.room⟩).trans (b.maximal _ p.region.strip.curve)

lemma Site.midpoint (p : Site r t d) (q : Site r u v) (hne : ¬(t=u ∧ d=v)) :
    ∃ s>r, Site s ((t+u)/2) ((d+v)/2) := by
  have h := p.region.mid q.region
  apply improve h p.mass
  · have hw : (3/10:ℝ)∈Icc (29/100) (36/100) := by constructor <;> norm_num
    have h₁ := eqn_bend p.mass hw h p.region
    have h₂ := eqn_bend p.mass hw h q.region
    have hp : 0<100000*(u-t)^2+100*(v-d)^2 := by
      by_cases ht : t=u
      · have hv := sub_ne_zero.mpr (show v≠d from fun he => hne ⟨ht,he.symm⟩)
        positivity
      have hv := sub_ne_zero.mpr (Ne.symm ht)
      positivity
    unfold linear at h₁ h₂
    linarith only [h₁,h₂,p.equation,q.equation,mul_pos fScale_pos hp]
  apply keep p.mass h
  intro w hw hx
  have h₁ := env_bend p.mass ⟨hw,hx⟩ h p.region
  have h₂ := env_bend p.mass ⟨hw,hx⟩ h q.region
  unfold linear at h₁ h₂
  linarith only [h₁,h₂,p.admissible w hw hx,q.admissible w hw hx]

/-- There is only one maximizing location, even before passing to the mass split. -/
theorem only_site (b : Best k) (p : Site (summit k) t d) (q : Site (summit k) u v) :
    t=u ∧ d=v := by
  by_contra hn
  obtain ⟨_,h₁,h₂⟩ := p.midpoint q hn
  exact h₁.not_ge (h₂.limit b)

lemma only_split {l : ℝ} (b : Best k) (c : Best l) (hr : 94006/100000≤summit k) : k=l := by
  have he := le_antisymm (b.maximal l c.curve) (c.maximal k b.curve)
  obtain ⟨t,ht⟩ := (peak b.curve).mem
  obtain ⟨u,hu⟩ := (peak c.curve).mem
  have p := at_room b.curve hr ht
  have q := at_room c.curve (hr.trans he.ge) hu
  rw [he] at q
  obtain ⟨rfl,h⟩ := only_site b p q
  exact mul_right_cancel₀ p.region.pos.ne' h

end Opt

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
