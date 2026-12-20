module

public import Ferry.Ratio

@[expose] public section
noncomputable section
namespace Ferry
open Set Filter Topology Four Tilt Harbor
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {r y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
variable {h₀ h₁ : ℝ→ℝ}
variable (e : ∀ᶠ t in atTop,HasDerivAt y₀ (y₁ t) t)
    (f₀ : ∀ᶠ t in atTop,HasDerivAt h₀ (h₁ t) t)
    (p : Tendsto y₀ atTop (𝓝 0)) (q₀ : Tendsto h₀ atTop (𝓝 0))
include e f₀ p q₀

lemma weak (z : ∀ᶠ t in atTop, y₁ t ≤ b*h₁ t) :
    ∀ᶠ t in atTop,b*h₀ t ≤ y₀ t := by
  have l : ∀ᶠ t in atTop,∃ u,HasDerivAt (fun t=>y₀ t-b*h₀ t) u t ∧ u≤0 := by
    filter_upwards [e,f₀,z] with t a k d
    exact ⟨_,a.sub (k.const_mul b),sub_nonpos.mpr d⟩
  have r:=p.sub (q₀.const_mul b)
  rw [mul_zero,sub_zero] at r
  filter_upwards [decreasing l] with s j
  exact sub_nonneg.mp (le_of_tendsto r (eventually_atTop.2 ⟨s,j⟩))

lemma upper (z : ∀ᶠ t in atTop, b*h₁ t ≤ y₁ t) :
    ∀ᶠ t in atTop,y₀ t ≤ b*h₀ t := by
  have r:=p.neg
  rw [neg_zero] at r
  exact (weak (y₀:=fun t=>-y₀ t) (y₁:=fun t=>-y₁ t) (e.mono fun _ d=>d.neg) f₀ r q₀
    (b:=-b) (z.mono fun _ k=>by linarith)).mono fun _ k=>by linarith

lemma end_ratio (a : ∀ᶠ t in atTop,0<h₀ t) (d : ∀ᶠ t in atTop,h₁ t<0)
    (k : Tendsto (fun t=>y₁ t/h₁ t) atTop (𝓝 b)) :
    Tendsto (fun t=>y₀ t/h₀ t) atTop (𝓝 b) := by
  apply tendsto_order.2
  constructor
  · intro x hx
    obtain ⟨m,h,l⟩:=exists_between hx
    have s := weak e f₀ p q₀ (b:=m) (((k.eventually (le_mem_nhds l)).and d).mono
      fun _ u=>(le_div_iff_of_neg u.2).mp u.1)
    exact (s.and a).mono fun _ u=>h.trans_le ((le_div_iff₀ u.2).mpr u.1)
  · intro x hx
    obtain ⟨m,l,h⟩:=exists_between hx
    have s := upper e f₀ p q₀ (b:=m) (((k.eventually (ge_mem_nhds l)).and d).mono
      fun _ u=>(div_le_iff_of_neg u.2).mp u.1)
    exact (s.and a).mono fun _ u=>lt_of_le_of_lt ((div_le_iff₀ u.2).mpr u.1) h

end Ferry
