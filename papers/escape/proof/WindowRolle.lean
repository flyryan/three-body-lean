import WindowPhysical

/-! An accumulation of zeros forces accumulations of zeros for every derivative. -/
namespace Three.Window
noncomputable section
open Symmetry RealPhase RealPhase.Data RealPhase.Data.Trace
variable {m : Data} {I K : Set ℝ} {p v : ℝ → Triple} {s t : ℝ}
  {ι : Type} [Fintype ι] {F : ι → Phase} {n : ℕ} {f : Phase}


open Filter Topology Set

def near (f : ℝ → ℝ) (s : ℝ) := ∃ᶠ t in 𝓝 s, t≠s ∧ f t=0

lemma at_zero {a : ℝ → ℝ} (z : near a s) (h : ContinuousAt a s) : a s=0 := by
  by_contra t
  exact z ((h.eventually_ne t).mono (fun _ j v => j v.2))

lemma rolle {a b : ℝ → ℝ} (z : near a s) (u : ∀ᶠ t in 𝓝 s, HasDerivAt a (b t) t) :
    near b s := by
  have k := at_zero z u.self_of_nhds.continuousAt
  intro h
  obtain ⟨l,r,e,w⟩ := mem_nhds_iff_exists_Ioo_subset.mp (u.and h)
  obtain ⟨t,⟨x,y⟩,g⟩ := (Filter.Frequently.and_eventually z
    (eventually_mem_set.mpr (Ioo_mem_nhds e.1 e.2))).exists
  have ct (i j) (p : Icc i j ⊆ Ioo l r) : ContinuousOn a (Icc i j) :=
    fun _ d => (w (p d)).1.continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne x with x|x
  · have p := Set.Icc_subset_Ioo g.1 e.2
    obtain ⟨c,v,d⟩ := exists_hasDerivAt_eq_zero (f':=b) x (ct _ _ p) (y.trans k.symm)
      (fun _ j => (w (p (Ioo_subset_Icc_self j))).1)
    exact (w (p (Ioo_subset_Icc_self v))).2 ⟨v.2.ne,d⟩
  have p := Set.Icc_subset_Ioo e.1 g.2
  obtain ⟨c,v,d⟩ := exists_hasDerivAt_eq_zero (f':=b) x (ct _ _ p) (k.trans y.symm)
    (fun _ j => (w (p (Ioo_subset_Icc_self j))).1)
  exact (w (p (Ioo_subset_Icc_self v))).2 ⟨v.1.ne',d⟩

end
end Three.Window
