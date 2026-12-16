module

public import ThreeBody.SpatialSignalCommon

/-! # Identical scalar observations propagate through isolated clock singularities -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Signal

variable {f g : ℝ → ℝ} {s : Set ℝ} {x : ℝ}

theorem Branched.identity (hf : Branched f x) (hg : Branched g x)
    (he : ∃ᶠ y in 𝓝[≠] x, f y = g y) : f =ᶠ[𝓝 x] g := by
  obtain ⟨n,hn,hm,hf',hg'⟩ := hf.common hg
  have hp := frequently_nhdsWithin_iff.mp he
  rw [← translated hm x, Filter.frequently_map] at hp
  change ∀ᶠ y in 𝓝 x, f y = g y
  rw [← translated hm x, Filter.eventually_map]
  apply (hf'.frequently_eq_iff_eventually_eq hg').mp
  apply frequently_nhdsWithin_iff.mpr
  exact hp.mono fun u h => ⟨h.1,by
    intro hu
    change u = 0 at hu
    exact h.2 (by simp [hu,hn])⟩

theorem Branched.propagate (hs : IsPreconnected s) (hf : ∀ t ∈ s, Branched f t)
    (hg : ∀ t ∈ s, Branched g t) (hx : x ∈ s) (he : f =ᶠ[𝓝 x] g) :
    ∀ t ∈ s, f =ᶠ[𝓝 t] g := by
  let A := {t : ℝ | f =ᶠ[𝓝 t] g}
  have ho : IsOpen A := isOpen_iff_mem_nhds.mpr
    fun t h => eventually_eventually_nhds.mpr h
  refine hs.subset_of_closure_inter_subset ho ⟨x,hx,he⟩ ?_
  rintro t ⟨ht,h⟩
  by_cases hu : t ∈ A
  · exact hu
  have hc : t ∈ closure (A \ {t}) := by
    have eq : A \ {t} = A := by
      ext y
      exact ⟨fun j => j.1,fun i => ⟨i,fun he => hu ((show y = t from he) ▸ i)⟩⟩
    rwa [eq]
  exact (hf t h).identity (hg t h)
    ((mem_closure_ne_iff_frequently_within.mp hc).mono fun _ h' =>
      (show f =ᶠ[_] g from h').self_of_nhds)

end ThreeBody.Space.Signal
