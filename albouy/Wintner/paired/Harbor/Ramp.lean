module

public import Harbor.Comparison

@[expose] public section
noncomputable section
namespace Harbor
open Set Filter Topology Four Tilt
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {y₀ y₁ : ℝ→ℝ}

lemma integrate_high {b : ℝ} (d : ∀ᶠ t in atTop, HasDerivAt y₀ (y₁ t) t)
    (e : ∀ᶠ t in atTop,y₁ t ≤ b) :
    ∃ c:ℝ, ∀ᶠ t in atTop, y₀ t ≤ b*t+c := by
  obtain ⟨c,h⟩:=integrate_low (y₀:=fun t=>-y₀ t) (y₁:=fun t=>-y₁ t) (b:=-b)
    (d.mono fun _ k=>k.neg) (e.mono fun _ k=>neg_le_neg k)
  exact ⟨-c,h.mono fun t ht=>by linarith⟩

lemma fall (a : ℝ) : Tendsto (fun t:ℝ=>a/t) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul a

lemma ramp_limit (d : ∀ᶠ t in atTop, HasDerivAt y₀ (y₁ t) t) (e : Tendsto y₁ atTop (𝓝 b)) :
    Tendsto (fun t=>y₀ t/t) atTop (𝓝 b) := by
  apply tendsto_order.2
  constructor
  · intro x hx
    obtain ⟨m,a,k⟩:=exists_between hx
    obtain ⟨C,h⟩:=integrate_low d (e.eventually (le_mem_nhds k))
    filter_upwards [h,(fall C).eventually (lt_mem_nhds (sub_neg.mpr a)),
      eventually_gt_atTop (0:ℝ)] with t l u b
    rw [lt_div_iff₀ b]
    linarith [(lt_div_iff₀ b).1 u]
  · intro x hx
    obtain ⟨m,k,a⟩:=exists_between hx
    obtain ⟨C,h⟩:=integrate_high d (e.eventually (ge_mem_nhds k))
    filter_upwards [h,(fall C).eventually (gt_mem_nhds (sub_pos.mpr a)),
      eventually_gt_atTop (0:ℝ)] with t l u b
    rw [div_lt_iff₀ b]
    linarith [(div_lt_iff₀ b).1 u]

end Harbor
