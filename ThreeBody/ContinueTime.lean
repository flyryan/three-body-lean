module

public import ThreeBody.LocalFlow

/-! # Continuing ordinary motions near a common time bound -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Release

theorem bounded_extension {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {K : Set X} (hk : IsCompact K) {P : ℝ → (ℝ → X) → Prop} {L : ℝ} {goal : Prop}
    (hi : ∃ r z, P r z)
    (hb : ∀ t z, P t z → t ≤ L ∧ z t ∈ K)
    (hl : ∀ x ∈ K, ∃ d : ℝ, 0 < d ∧ ∀ᶠ y in 𝓝 x, ∀ t z, P t z → z t = y →
      goal ∨ ∃ w, P (t+d) w) : goal := by
  let S := {u : ℝ | ∃ z, P u z}
  have hs : S.Nonempty := hi
  have hh : BddAbove S := ⟨L,fun _ h => by obtain ⟨z,hz⟩ := h;exact (hb _ z hz).1⟩
  obtain ⟨t,_,ht,h⟩ := exists_seq_tendsto_sSup hs hh
  choose z hz using (show ∀ n, ∃ z, P (t n) z from h)
  obtain ⟨x,hx,φ,hφ,he⟩ := hk.tendsto_subseq (x := fun n => z n (t n))
    (fun n => (hb _ _ (hz n)).2)
  obtain ⟨d,hd,hl'⟩ := hl x hx
  have hm : sSup S - d < sSup S := by linarith
  obtain ⟨n,h₁,h₂⟩ := ((he.eventually hl').and
    ((ht.comp hφ.tendsto_atTop).eventually (lt_mem_nhds hm))).exists
  rcases h₁ (t (φ n)) (z (φ n)) (hz (φ n)) rfl with hg|⟨w,hw⟩
  · exact hg
  have hn := le_csSup hh (show t (φ n)+d ∈ S from ⟨w,hw⟩)
  change sSup S - d < t (φ n) at h₂
  linarith only [h₂,hn]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : E → E} {T d t : ℝ} {z w : ℝ → E}

def splice (z w : ℝ → E) (T s : ℝ) := if s ≤ T then z s else w (s-T)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma before (z w : ℝ → E) (ht : t ≤ T) : splice z w T t = z t :=
  ite_eq_left ht

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma after (h : w 0 = z T) (ht : T ≤ t) : splice z w T t = w (t-T) := by
  rcases ht.eq_or_lt with e|e
  · subst t;rw [before z w le_rfl,sub_self,h]
  exact ite_eq_right e.not_ge

lemma splice_derivative (ht : t ∈ Icc 0 (T+d)) (h : w 0 = z T)
    (hz : ∀ u ∈ Icc 0 T, HasDerivAt z (F (z u)) u)
    (hw : ∀ u ∈ Icc 0 d, HasDerivAt w (F (w u)) u) :
    HasDerivAt (splice z w T) (F (splice z w T t)) t := by
  have hr (u : ℝ) (hu : u ∈ Icc T (T+d)) :
      HasDerivAt (fun a => w (a-T)) (F (w (u-T))) u :=
    HasDerivAt.comp_sub_const u T (hw (u-T)
      ⟨sub_nonneg.mpr hu.1,by linarith only [hu.2]⟩)
  rcases lt_trichotomy t T with h₁|h₁|h₁
  · rw [before z w h₁.le]
    exact (hz t ⟨ht.1,h₁.le⟩).congr_of_eventuallyEq
      (eventually_of_mem (ge_mem_nhds h₁) fun _ hu => before z w hu)
  · subst t
    have hl : HasDerivWithinAt (splice z w T) (F (splice z w T T)) (Iic T) T := by
      rw [before z w le_rfl]
      exact (hz T ⟨ht.1,le_rfl⟩).hasDerivWithinAt.congr_of_mem
        (fun _ hu => before z w hu) self_mem_Iic
    have hh : HasDerivWithinAt (splice z w T) (F (splice z w T T)) (Ici T) T := by
      rw [after h le_rfl]
      exact (hr T ⟨le_rfl,ht.2⟩).hasDerivWithinAt.congr_of_mem
        (fun _ hu => after h hu) self_mem_Ici
    exact (hl.union hh).hasDerivAt (by rw [Iic_union_Ici];exact univ_mem)
  rw [after h h₁.le]
  exact (hr t ⟨h₁.le,ht.2⟩).congr_of_eventuallyEq
    (eventually_of_mem (le_mem_nhds h₁) fun _ hu => after h hu)

end ThreeBody.Release
