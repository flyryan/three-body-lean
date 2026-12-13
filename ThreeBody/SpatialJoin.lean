module

public import ThreeBody.SpatialIdentify

/-! # Gluing two one-sided lifts using the physical passage conditions -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

lemma OrdinaryArc.one_side (A : OrdinaryArc M e f g D) (ho : IsOpen D)
    (hc : IsPreconnected D) {l : Filter ℝ} [l.NeBot] (hD : D ∈ l)
    (hl : l ≤ 𝓝[≠] t) (G : Law M e f g t) :
    ∃ z, Seen M e f t z ∧ record M e z t =ᶠ[l] f := by
  obtain ⟨a,ha⟩ := Filter.nonempty_of_mem hD
  obtain ⟨z,H,hz⟩ := A.represented ho hc ha
  have h' := hl.trans nhdsWithin_le_nhds
  have he : record M e z a =ᶠ[l] f := eventually_of_mem hD (fun _ hu => hz hu)
  have h₀ := tendsto_nhds_unique_of_eventuallyEq
    ((H.record_cont a).continuousAt.tendsto.mono_left h') (G.cont.tendsto.mono_left h') he
  have ha' : 0 < M.spread (record M e z a t) := by rw [h₀]; exact G.apart
  have hi : t-a ∈ lifetime M e z := live_of_spread ha'
  refine ⟨focus M e z (t-a),⟨H.focused _,?_⟩,?_⟩
  · rw [H.recenter hi]
    exact he.frequently.filter_mono hl
  rwa [H.recenter hi]

theorem Law.patch (G : Law M e f g t) (h : ∀ᶠ s in 𝓝 t, Law M e f g s) :
    ∃ z, Run M e z ∧ record M e z t =ᶠ[𝓝 t] f := by
  have h₀ := (h.filter_mono nhdsWithin_le_nhds).and G.isolated
  obtain ⟨a,ha,hA⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (h₀.filter_mono (nhdsLT_le_nhdsNE _))
  obtain ⟨b,hb,hB⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h₀.filter_mono (nhdsGT_le_nhdsNE _))
  have A : OrdinaryArc M e f g (Ioo a t) := fun _ hu => hA hu
  have B : OrdinaryArc M e f g (Ioo t b) := fun _ hu => hB hu
  obtain ⟨z,H,hz⟩ := A.one_side isOpen_Ioo isPreconnected_Ioo
    (Ioo_mem_nhdsLT ha) (nhdsLT_le_nhdsNE _) G
  obtain ⟨w,W,hw⟩ := B.one_side isOpen_Ioo isPreconnected_Ioo
    (Ioo_mem_nhdsGT hb) (nhdsGT_le_nhdsNE _) G
  have he : record M e z t = record M e w t := by
    funext u
    rw [record,(H.unique W G).relative,record]
  have h₁ : ∀ᶠ u in 𝓝[≠] t, record M e z t u = f u := by
    rw [←nhdsLT_sup_nhdsGT,eventually_sup]
    exact ⟨hz,by rwa [he]⟩
  refine ⟨z,H.run,?_⟩
  filter_upwards [eventually_nhdsWithin_iff.mp h₁] with u hu
  by_cases h' : u = t
  · rw [h',record,sub_self,H.run.starts.1,H.agrees G.cont]
  exact hu h'

end ThreeBody.Space
