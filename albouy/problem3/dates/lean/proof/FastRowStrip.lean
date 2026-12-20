import FastRowExtract

/-! Nonzero leading denominator and the anchor product after common powers are removed. -/
namespace Three.FastRow
noncomputable section
open Filter Topology Set PoleClock
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {O U : Set E} {J : Set ℝ} {M : Submodule ℝ (ℝ → ℝ)}
variable {f g : ℝ × E → ℝ → ℝ} {x : E} {t : ℝ}

variable {k : ℕ}

theorem Stripped.active (r : Stripped U J k f g) (a : Row O M g)
    (i : x ∈ U) (b : U ⊆ O) (j : t ∈ J) (z : g (0,x) t ≠ 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), f (s,x) t ≠ 0 := by
  have w : Tendsto (fun s : ℝ => (s,x)) (𝓝[>] 0) (𝓝 (0,x)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi (0:ℝ)) tendsto_id).prodMk_nhds
      tendsto_const_nhds
  filter_upwards [w.eventually (r x i),self_mem_nhdsWithin,w.eventually
    (((a.slice t).analytic (b i)).continuousAt.eventually_ne z)] with s q s0 u
  rw [q t j]
  exact mul_ne_zero (pow_ne_zero _ (show 0 < s from s0).ne') u

theorem Stripped.drop (r : Stripped U J k f g) (a : Row O M g)
    (i : x ∈ U) (b : U ⊆ O) (j : t ∈ J) (z : ∀ w, f w t = 0) :
    g (0,x) t = 0 := by
  by_contra p
  obtain ⟨s,ne⟩ := (r.active a i b j p).exists
  exact ne (z _)

omit [NormedSpace ℝ E] in
theorem Stripped.anchor {V : Set E} (r : Stripped U J k f g) (y : V ⊆ U) (j : t ∈ J) :
    Stripped V J (k+k) (fun z u => f z u * f z t) (fun z u => g z u * g z t) := by
  intro x b
  filter_upwards [r x (y b)] with z d u p
  rw [d _ p,d _ j,pow_add]
  ring

end
end Three.FastRow
