module

public import Harbor.Turn

@[expose] public section
noncomputable section
namespace Harbor
open Set Filter Topology Four Tilt
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
lemma near {P : ℝ→Prop} (h : ∀ᶠ s in atTop,P s) :
    ∀ᶠ t in atTop, ∀ᶠ s in 𝓝 t, P s := by
  obtain ⟨a,k⟩:=eventually_atTop.1 h
  filter_upwards [eventually_gt_atTop a] with t ht
  filter_upwards [lt_mem_nhds ht] with s hs using k s hs.le

lemma transfer (S : ∀ᶠ t in atTop,ContDiffAt ℝ ∞ n t)
    (d : ∀ᶠ t in atTop,HasDerivAt z (w t) t ∧ HasDerivAt w (f t) t)
    (p : ∀ᶠ t in atTop,n t ⬝ᵥ z t=0) (a : ∀ᶠ t in atTop,n t ⬝ᵥ f t=0) :
    ∀ᶠ t in atTop,At n t (z t) (w t) (f t) := by
  have l : ∀ᶠ t in atTop,deriv n t ⬝ᵥ z t+n t ⬝ᵥ w t=0 := by
    filter_upwards [S,d,near p] with t ht e r
    exact (pairing (derivative ht) e.1).unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq r)
  have k : ∀ᶠ t in atTop,deriv (deriv n) t ⬝ᵥ z t+2*(deriv n t ⬝ᵥ w t)=0 := by
    filter_upwards [S,d,near l,a] with t ht e r b
    have u:=((pairing (derivative (regular ht)) e.1).add
      (pairing (derivative ht) e.2)).unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq r)
    linear_combination u-b
  filter_upwards [S,d,p,a,l,k,near k] with t ht e h₀ h₁ h₂ h₃ v
  refine ⟨h₀,h₁,h₂,h₃,?_⟩
  have u:=((pairing (derivative (regular (regular ht))) e.1).add
      ((pairing (derivative (regular ht)) e.2).const_mul 2)).unique
      ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq v)
  linear_combination u

lemma smooth_normal (x₀ : ContDiffAt ℝ ∞ x t) (y₀ : ContDiffAt ℝ ∞ y t) (p : t≠0) :
    ContDiffAt ℝ ∞ (normal x y) t := by
  have X : ContDiffAt ℝ ∞ (fun s:ℝ=>s⁻¹ • x s) t := (contDiffAt_id.inv p).smul x₀
  have Y : ContDiffAt ℝ ∞ (fun s:ℝ=>s⁻¹ • y s) t := (contDiffAt_id.inv p).smul y₀
  have p (i j : Fin 3) := (contDiffAt_pi.mp X i).mul (contDiffAt_pi.mp Y j)
  unfold normal
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact (p 1 2).sub (p 2 1)
  · exact (p 2 0).sub (p 0 2)
  exact (p 0 1).sub (p 1 0)

end Harbor
