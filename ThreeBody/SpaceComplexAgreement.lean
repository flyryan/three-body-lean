module

public import ThreeBody.SpaceAnalyticGlue

/-! # From local uniqueness to agreement on larger convex domains -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open Metric
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {G : F → F} {A r : ℝ}

/-- The auxiliary contraction radius can be arbitrarily small. A chain of
overlapping disks propagates equality on the full convex set. -/
lemma DiscBound.connected {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F]
    {s : Set 𝕜} {c : 𝕜} {g k : 𝕜 → F} (h : DiscBound G A r)
    (hs : Convex ℝ s) (hc : c ∈ s) (hval : g c = k c)
    (bg : ∀ z ∈ s, ‖g z‖ ≤ 2) (bk : ∀ z ∈ s, ‖k z‖ ≤ 2)
    (dg : ∀ z ∈ s, HasDerivAt g (G (g z)) z)
    (dk : ∀ z ∈ s, HasDerivAt k (G (k z)) z) : EqOn g k s := by
  have step (x y : 𝕜) (hx : x ∈ s) (hy : y ∈ s) (hd : dist y x < r)
      (he : g x = k x) : g y = k y := by
    have H : EqOn g k (s ∩ ball x r) := h.unique (hs.inter (convex_ball _ _))
      ⟨hx,mem_ball_self h.pos⟩ inter_subset_right he
      (fun _ hz => bg _ hz.1) (fun _ hz => bk _ hz.1)
      (fun _ hz => dg _ hz.1) (fun _ hz => dk _ hz.1)
    exact H ⟨hy,hd⟩
  intro z hz
  refine hs.isPreconnected.induction₂' (fun x y => g x = k x → g y = k y) ?_
    (fun _ _ _ _ _ _ h₁ h₂ => h₂ ∘ h₁) hc hz hval
  intro x hx
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x h.pos)] with y hy hd
  exact ⟨step x y hx hy hd,step y x hy hx ((dist_comm x y).trans_lt hd)⟩

variable [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]

lemma DiscBound.real_connected {a ρ : ℝ} (hp : 0 < ρ) {g : ℂ → F} {v : ℝ → F} (h : DiscBound G A r)
    (hg : g a = v a) (bg : ∀ z ∈ ball (a : ℂ) ρ, ‖g z‖ ≤ 2)
    (dg : ∀ z ∈ ball (a : ℂ) ρ, HasDerivAt g (G (g z)) z)
    (dv : ∀ t : ℝ, HasDerivAt v (G (v t)) t) (bv : ∀ t : ℝ, ‖v t‖ ≤ 1) :
    ∀ t ∈ ball a ρ, g (t : ℂ) = v t := by
  have hu : EqOn (fun t : ℝ => g t) v (ball a ρ) := by
    refine h.connected (convex_ball _ _) (mem_ball_self hp) hg
      (fun t ht => bg _ (cast_mem_disk ht)) (fun t _ => (bv t).trans (by norm_num))
      ?_ (fun t _ => dv t)
    intro t ht
    have ht' : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := by
      have h₀ := Complex.ofRealCLM.hasDerivAt (x := t)
      rw [show Complex.ofRealCLM 1 = 1 by simp] at h₀
      exact h₀
    simpa only [Function.comp_def, one_smul] using
      (dg _ (cast_mem_disk ht)).scomp t ht'
  exact fun _ ht => hu ht


end ThreeBody.Space
