module

public import ThreeBody.SpatialFlight

/-! # The center of mass keeps its velocity even across contacts -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

lemma on_interval {c : ℝ → E} (ho : IsOpen D) (hc : IsPreconnected D)
    (h : ∀ s ∈ D, HasDerivAt c 0 s) (ht : t ∈ D) (hu : u ∈ D) : c t = c u :=
  ho.is_const_of_deriv_eq_zero hc (fun s hs => (h s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (h s hs).deriv) ht hu

lemma drift_deriv {c : ℝ → E} (h : DifferentiableAt ℝ c t) (b : E) :
    HasDerivAt (fun s => c s - s • b) (deriv c t - b) t := by
  simpa only [one_smul] using! h.hasDerivAt.sub ((hasDerivAt_id' t).smul_const b)

lemma coast {c : ℝ → E} (ho : IsOpen D) (hc : IsPreconnected D)
    {l : Filter ℝ} [l.NeBot] (hD : D ∈ l) (hl : l ≤ 𝓝[≠] t)
    (hd : DifferentiableAt ℝ c t)
    (h : ∀ s ∈ D, DifferentiableAt ℝ c s ∧ HasDerivAt (deriv c) 0 s) :
    ∀ᶠ s in l, deriv c s = deriv c t := by
  obtain ⟨a,ha⟩ := Filter.nonempty_of_mem hD
  have he (s : ℝ) (hs : s ∈ D) : deriv c s = deriv c a :=
    on_interval ho hc (fun u hu => (h u hu).2) hs ha
  have dh (s : ℝ) (hs : s ∈ D) : HasDerivAt (fun v => c v - v • deriv c a) 0 s := by
    simpa only [he s hs,sub_self] using drift_deriv (h s hs).1 (deriv c a)
  have hh : ∀ᶠ s in l, c s - s • deriv c a = c a - a • deriv c a :=
    eventually_of_mem hD (fun _ hs => on_interval ho hc dh hs ha)
  have ht := derivative_fixed (drift_deriv hd (deriv c a))
    (hasDerivAt_const t (c a - a • deriv c a)) (hh.frequently.filter_mono hl)
  exact eventually_of_mem hD (fun _ hs => (he _ hs).trans (sub_eq_zero.mp ht).symm)

lemma bridge {c : ℝ → E} (hd : DifferentiableAt ℝ c t)
    (h : ∀ᶠ s in 𝓝[≠] t, DifferentiableAt ℝ c s ∧ HasDerivAt (deriv c) 0 s) :
    HasDerivAt (deriv c) 0 t := by
  obtain ⟨a,ha,hA⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (h.filter_mono (nhdsLT_le_nhdsNE _))
  obtain ⟨b,hb,hB⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h.filter_mono (nhdsGT_le_nhdsNE _))
  have he : ∀ᶠ s in 𝓝[≠] t, deriv c s = deriv c t := by
    rw [←nhdsLT_sup_nhdsGT,eventually_sup]
    exact ⟨coast isOpen_Ioo isPreconnected_Ioo (Ioo_mem_nhdsLT ha)
      (nhdsLT_le_nhdsNE _) hd (fun _ hu => hA hu),
      coast isOpen_Ioo isPreconnected_Ioo (Ioo_mem_nhdsGT hb)
      (nhdsGT_le_nhdsNE _) hd (fun _ hu => hB hu)⟩
  apply (hasDerivAt_const t (deriv c t)).congr_of_eventuallyEq
  filter_upwards [eventually_nhdsWithin_iff.mp he] with s hs
  by_cases h' : s = t
  · rw [h']
  exact hs h'

end ThreeBody.Space
