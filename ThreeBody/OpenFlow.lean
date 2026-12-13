module

public import ThreeBody.CompactFlow
public import ThreeBody.BrakeStart

/-! # A compact limit on every proper prefix gives one coherent open solution -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Release

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {ι : Type*} {L : Filter ι} {F : X → X} {P : X → Prop}
variable {z w : ℝ → X} {y : ι → ℝ → X} {x : X} {T t r : ℝ}

def OpenFlow (F : X → X) (P : X → Prop) (T : ℝ) (z : ℝ → X) :=
  ∀ u ∈ Ico 0 T, P (z u) ∧ HasDerivAt z (F (z u)) u

omit [CompleteSpace X] in
lemma OpenFlow.prefix (H : OpenFlow F P T z) (ht : t < T) : FlowPiece F P t z :=
  fun _ hu => H _ ⟨hu.1,hu.2.trans_lt ht⟩

omit [CompleteSpace X] in
lemma OpenFlow.same (H : OpenFlow F P T z) (G : OpenFlow F P T w)
    (hs : ∀ x, P x → ContDiffAt ℝ 1 F x) (he : z 0 = w 0) :
    EqOn z w (Ico 0 T) :=
  fun _ ht => (H.prefix ht.2).same (G.prefix ht.2) hs he (right_mem_Icc.mpr ht.1)

omit [CompleteSpace X] in
theorem combine_pieces (ht : 0 < T) (hs : ∀ x, P x → ContDiffAt ℝ 1 F x)
    (ha : ∀ t ∈ Ico 0 T, ∃ z : ℝ → X, z 0 = x ∧ FlowPiece F P t z) :
    ∃ z : ℝ → X, z 0 = x ∧ OpenFlow F P T z := by
  classical
  choose! f hf h using ha
  let g := fun t => f t t
  have h0 := left_mem_Ico.mpr ht
  have hg : g 0 = x := hf 0 h0
  have he (t) (ht' : t ∈ Ico 0 T) : EqOn g (f t) (Icc 0 t) := by
    intro u hu
    have hu' : u ∈ Ico 0 T := ⟨hu.1,hu.2.trans_lt ht'.2⟩
    exact (h u hu').same ((h t ht').prefix hu.2) hs
      ((hf u hu').trans (hf t ht').symm) (right_mem_Icc.mpr hu.1)
  have hc : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := by
    obtain ⟨s,hs₁,hs₂⟩ := exists_between ht
    rw [hg,← hf s ⟨hs₁.le,hs₂⟩]
    apply (((h s ⟨hs₁.le,hs₂⟩ _ (left_mem_Icc.mpr hs₁.le)).2.continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds).congr'
    filter_upwards [Ioo_mem_nhdsGT hs₁] with u hu
    exact (he s ⟨hs₁.le,hs₂⟩ (Ioo_subset_Icc_self hu)).symm
  have hd : ∀ t ∈ Ioo 0 T, HasDerivAt g (F (g t)) t := by
    intro t hu
    obtain ⟨u,h₁,h₂⟩ := exists_between hu.2
    have h₃ := (hu.1.trans h₁).le
    have ha' := he u ⟨h₃,h₂⟩
    rw [ha' (show t ∈ Icc 0 u from ⟨hu.1.le,h₁.le⟩)]
    apply (h u ⟨h₃,h₂⟩ t ⟨hu.1.le,h₁.le⟩).2.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hu.1 h₁] with v hv
    exact ha' (Ioo_subset_Icc_self hv)
  have hp (u) (hu : u ∈ Ico 0 T) : P (g u) := (h u hu _ (right_mem_Icc.mpr hu.1)).1
  refine ⟨tangentStart g (F (g 0)),(tangentStart_eq _ _ le_rfl).trans hg,?_⟩
  intro t hu
  rw [tangentStart_eq _ _ hu.1]
  exact ⟨hp t hu,tangent_deriv ht hc ((hs _ (hp 0 h0)).continuousAt.tendsto.comp hc) hd hu⟩

theorem compact_open_flow [L.NeBot] (ht : 0 < T)
    (hs : ∀ x, P x → ContDiffAt ℝ 1 F x) (ho : ∀ x, P x → ∀ᶠ y in 𝓝 x, P y)
    (hi : Tendsto (fun i => y i 0) L (𝓝 x))
    (hy : ∀ t ∈ Ico 0 T, ∀ᶠ i in L, FlowPiece F P t (y i))
    (hb : ∀ t ∈ Ico 0 T, ∃ K : Set X, IsCompact K ∧ (∀ a ∈ K, P a) ∧
      ∀ u ∈ Icc 0 t, ∀ᶠ i in L, y i u ∈ K) :
    ∃ z : ℝ → X, z 0 = x ∧ OpenFlow F P T z ∧
      ∀ t ∈ Ico 0 T, Tendsto (fun i => y i t) L (𝓝 (z t)) := by
  have ha (t) (hu : t ∈ Ico 0 T) : ∃ z : ℝ → X, z 0 = x ∧ FlowPiece F P t z := by
    obtain ⟨K,hk,hp,hg⟩ := hb t hu
    exact compact_flow hu.1 hs ho hi (hy _ hu) hk hp hg
  obtain ⟨z,hz,H⟩ := combine_pieces ht hs ha
  exact ⟨z,hz,H,fun t hu => (H.prefix hu.2).limit hu.1 hs ho (hz.symm ▸ hi) (hy _ hu)⟩

end ThreeBody.Release
