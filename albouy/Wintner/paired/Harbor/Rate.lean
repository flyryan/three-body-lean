module

public import Harbor.Ramp

@[expose] public section
noncomputable section
namespace Harbor
open Set Filter Topology Four Tilt
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {e f₁ : ℝ→ℝ}

lemma upward (d : ∀ᶠ t in atTop,HasDerivAt e (f₁ t) t)
    (p : ∀ᶠ t in atTop,0≤ e t) (a : ∀ᶠ t in atTop,f₁ t ≤ b) :
    0 ≤ b := by
  obtain ⟨C,m⟩:=integrate_high d a
  have h := (fall C).const_add b
  rw [add_zero] at h
  apply ge_of_tendsto h
  filter_upwards [m,p,eventually_gt_atTop (0:ℝ)] with t k l r
  field_simp
  linarith

lemma strict (d : ∀ᶠ t in atTop, HasDerivAt e (f₁ t) t)
    (p : ∀ᶠ t in atTop,0 < f₁ t) :
    ∃ s : ℝ, StrictMonoOn e (Ici s) := by
  obtain ⟨s,h⟩:=eventually_atTop.1 (d.and p)
  refine ⟨s,strictMonoOn_of_deriv_pos (convex_Ici _) ?_ ?_⟩
  · exact fun t ht=>(h t ht).1.continuousAt.continuousWithinAt
  intro t ht
  obtain ⟨l,m⟩:=h t (interior_subset ht)
  rwa [l.deriv]

end Harbor
