module

public import Harbor.Answer

@[expose] public section
noncomputable section
namespace Ferry
open Set Filter Topology Four Tilt Harbor
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {r y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
variable {h₀ h₀₁ : ℝ→ℝ}

lemma low (e : ∀ᶠ t in atTop, HasDerivAt y₀ (y₁ t) t)
    (f : ∀ᶠ t in atTop, HasDerivAt h₀ (h₀₁ t) t)
    (p : ∀ᶠ t in atTop,b*h₀₁ t≤y₁ t) :
    ∃ C, ∀ᶠ t in atTop, b*h₀ t+C≤y₀ t := by
  have z : ∀ᶠ t in atTop, ∃ u,HasDerivAt (fun t=>y₀ t-b*h₀ t) u t ∧ 0≤u := by
    filter_upwards [e,f,p] with t a k l
    exact ⟨_,a.sub (k.const_mul b),sub_nonneg.mpr l⟩
  obtain ⟨s,k⟩:=(increasing z).exists
  exact ⟨y₀ s-b*h₀ s,eventually_atTop.2 ⟨s,fun t ht=>by linarith [k t ht]⟩⟩

lemma high (e : ∀ᶠ t in atTop, HasDerivAt y₀ (y₁ t) t)
    (f : ∀ᶠ t in atTop, HasDerivAt h₀ (h₀₁ t) t)
    (p : ∀ᶠ t in atTop,y₁ t ≤ b*h₀₁ t) :
    ∃ C, ∀ᶠ t in atTop, y₀ t≤b*h₀ t+C := by
  obtain ⟨C,k⟩:=low (y₀:=fun t=>-y₀ t) (y₁:=fun t=>-y₁ t)
    (b:=-b) (e.mono fun _ k=>k.neg) f (p.mono fun _ k=>by linarith)
  exact ⟨-C,k.mono fun _ ht=>by linarith⟩

lemma infinite_ratio (e : ∀ᶠ t in atTop,HasDerivAt y₀ (y₁ t) t)
    (f : ∀ᶠ t in atTop,HasDerivAt h₀ (h₀₁ t) t)
    (g : Tendsto h₀ atTop atTop) (d : ∀ᶠ t in atTop,0<h₀₁ t)
    (k : Tendsto (fun t=>y₁ t/h₀₁ t) atTop (𝓝 b)) :
    Tendsto (fun t=>y₀ t/h₀ t) atTop (𝓝 b) := by
  apply tendsto_order.2
  constructor
  · intro x hx
    obtain ⟨m,a,z⟩:=exists_between hx
    obtain ⟨C,hc⟩:=low e f (b:=m) (((k.eventually (le_mem_nhds z)).and d).mono
      fun _ v=>(le_div_iff₀ v.2).1 v.1)
    filter_upwards [hc,((fall C).comp g).eventually (lt_mem_nhds (sub_neg.mpr a)),
      g.eventually (eventually_gt_atTop (0:ℝ))] with t r l u
    rw [lt_div_iff₀ u]
    linarith [(lt_div_iff₀ u).1 l]
  · intro x hx
    obtain ⟨m,a,z⟩:=exists_between hx
    obtain ⟨C,hc⟩:=high e f (b:=m) (((k.eventually (ge_mem_nhds a)).and d).mono
      fun _ v=>(div_le_iff₀ v.2).1 v.1)
    filter_upwards [hc,((fall C).comp g).eventually (gt_mem_nhds (sub_pos.mpr z)),
      g.eventually (eventually_gt_atTop (0:ℝ))] with t r l u
    rw [div_lt_iff₀ u]
    linarith [(div_lt_iff₀ u).1 l]

end Ferry
