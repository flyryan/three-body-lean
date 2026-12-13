module

public import ThreeBody.OpenFlow

/-! # An ordinary motion in a compact set extends with derivatives through the endpoint -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Release

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {ι : Type*} {L : Filter ι} {F : X → X} {P : X → Prop}
variable {z w : ℝ → X} {y : ι → ℝ → X} {x : X} {T t r : ℝ}

theorem extend_until (ht : 0 < T) (hs : ∀ x, P x → ContDiffAt ℝ 1 F x)
    (ho : ∀ x, P x → ∀ᶠ y in 𝓝 x, P y) (H : OpenFlow F P T z)
    {K : Set X} (hk : IsCompact K) (hp : ∀ a ∈ K, P a)
    (hb : ∀ t ∈ Ico 0 T, z t ∈ K) :
    ∃ w : ℝ → X, EqOn w z (Ico 0 T) ∧ FlowPiece F P T w := by
  let A := fun t w => t ∈ Ico 0 T ∧ w 0 = z 0 ∧ FlowPiece F P t w
  refine bounded_extension (L := T) (P := A) hk ⟨0,z,left_mem_Ico.mpr ht,rfl,H.prefix ht⟩ ?_ ?_
  · rintro t w ⟨hu,he,G⟩
    have hw : w t = z t := G.same (H.prefix hu.2) hs he (right_mem_Icc.mpr hu.1)
    exact ⟨hu.2.le,hw.symm ▸ hb _ hu⟩
  intro a ha
  obtain ⟨d,hd,he⟩ := flow_near (hs _ (hp a ha)) (ho _ (hp a ha))
  refine ⟨d,hd,?_⟩
  filter_upwards [he] with b h
  obtain ⟨w,hw,G⟩ := h
  intro t u hu hb'
  obtain ⟨ht',hz,G₁⟩ := hu
  have hj : FlowPiece F P (t+d) (splice u w t) :=
    G₁.link (by rw [add_sub_cancel_left];exact G) (hw.trans hb'.symm)
  have hi : splice u w t 0 = z 0 := (before u w ht'.1).trans hz
  rcases lt_or_ge (t+d) T with h₁|h₁
  · exact Or.inr ⟨_,⟨add_nonneg ht'.1 hd.le,h₁⟩,hi,hj⟩
  refine Or.inl ⟨_,?_,hj.prefix h₁⟩
  exact fun _ hr => ((hj.prefix h₁).prefix hr.2.le).same (H.prefix hr.2)
    hs hi (right_mem_Icc.mpr hr.1)

end ThreeBody.Release
