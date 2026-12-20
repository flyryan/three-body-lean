module

public import Harbor.Duo

@[expose] public section
noncomputable section
namespace Harbor
open Set Filter Topology Four Tilt
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {y₀ y₁ : ℝ→ℝ}

lemma increasing (d : ∀ᶠ t in atTop, ∃ a,HasDerivAt y₀ a t ∧ 0≤a) :
    ∀ᶠ s in atTop,∀ t,s≤t → y₀ s ≤ y₀ t := by
  obtain ⟨b,h⟩:=eventually_atTop.1 d
  have m : MonotoneOn y₀ (Ici b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun t ht=>(h t ht).choose_spec.1.continuousAt.continuousWithinAt
    · exact fun t ht=>(h t (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt
    intro t ht
    obtain ⟨a,o,k⟩:=h t (interior_subset ht)
    rwa [o.deriv]
  exact eventually_atTop.2 ⟨b,fun s hs t ht=>m hs (hs.trans ht) ht⟩

lemma decreasing (d : ∀ᶠ t in atTop, ∃ a,HasDerivAt y₀ a t ∧ a≤0) :
    ∀ᶠ s in atTop,∀ t,s≤t → y₀ t ≤ y₀ s := by
  have e : ∀ᶠ t in atTop, ∃ a,HasDerivAt (fun t=>-y₀ t) a t ∧ 0≤a := by
    filter_upwards [d] with t h
    obtain ⟨a,q,b⟩:=h
    exact ⟨_,q.neg,neg_nonneg.mpr b⟩
  filter_upwards [increasing e] with s h
  exact fun t ht=>neg_le_neg_iff.mp (h t ht)

lemma integrate_low {b : ℝ} (d : ∀ᶠ t in atTop, HasDerivAt y₀ (y₁ t) t)
    (e : ∀ᶠ t in atTop,b≤y₁ t) :
    ∃ c:ℝ, ∀ᶠ t in atTop, b*t+c ≤ y₀ t := by
  have f : ∀ᶠ t in atTop,∃ a,HasDerivAt (fun t=>y₀ t-b*t) a t ∧ 0≤a := by
    filter_upwards [d,e] with t h k
    exact ⟨_,h.sub ((hasDerivAt_id' t).const_mul b),by linarith⟩
  obtain ⟨s,h⟩:=(increasing f).exists
  exact ⟨y₀ s-b*s, eventually_atTop.2 ⟨s,fun t ht=>by linarith [h t ht]⟩⟩

end Harbor
