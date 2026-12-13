module

public import ThreeBody.Tracked

/-! # Continuing an ordinary solution in a compact limit of other solutions -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Release

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {ι : Type*} {L : Filter ι} {F : X → X} {P : X → Prop}
variable {z w : ℝ → X} {y : ι → ℝ → X} {x : X} {T t r : ℝ}

theorem FlowPiece.limit (H : FlowPiece F P t z) (ht : 0 ≤ t)
    (hs : ∀ x, P x → ContDiffAt ℝ 1 F x) (ho : ∀ x, P x → ∀ᶠ y in 𝓝 x, P y)
    (hi : Tendsto (fun i => y i 0) L (𝓝 (z 0)))
    (hy : ∀ᶠ i in L, FlowPiece F P t (y i)) :
    Tendsto (fun i => y i t) L (𝓝 (z t)) := by
  apply tendsto_nhds.mpr
  intro S hS hz
  filter_upwards [hy,hi.eventually (H.tracked ht hs ho _ (hS.mem_nhds hz))] with i h hi
  obtain ⟨u,hu,h₁,h₂⟩ := hi
  have he : u t = y i t := h₁.same h hs hu (right_mem_Icc.mpr ht)
  change y i t ∈ S
  exact he ▸ (show u t ∈ S from h₂)

theorem compact_flow [L.NeBot] (ht : 0 ≤ T)
    (hs : ∀ x, P x → ContDiffAt ℝ 1 F x) (ho : ∀ x, P x → ∀ᶠ y in 𝓝 x, P y)
    (hi : Tendsto (fun i => y i 0) L (𝓝 x))
    (hy : ∀ᶠ i in L, FlowPiece F P T (y i))
    {K : Set X} (hk : IsCompact K) (hp : ∀ a ∈ K, P a)
    (hb : ∀ t ∈ Icc 0 T, ∀ᶠ i in L, y i t ∈ K) :
    ∃ z : ℝ → X, z 0 = x ∧ FlowPiece F P T z := by
  let A := fun t z => t ∈ Icc 0 T ∧ z 0 = x ∧ FlowPiece F P t z
  have h₀ := left_mem_Icc.mpr ht
  have hp₀ := hp x (hk.isClosed.mem_of_tendsto hi (hb 0 h₀))
  refine bounded_extension (L := T) (P := A) hk ?_ ?_ ?_
  · obtain ⟨d,hd,he⟩ := flow_near (hs _ hp₀) (ho _ hp₀)
    obtain ⟨u,hu,hw⟩ := he.self_of_nhds
    exact ⟨0,u,h₀,hu,FlowPiece.prefix (F := F) (P := P) hw hd.le⟩
  · rintro t z ⟨hu,hz,H⟩
    have hv := H.limit hu.1 hs ho (by rw [hz];exact hi)
      (hy.mono (fun _ G => G.prefix hu.2))
    exact ⟨hu.2,hk.isClosed.mem_of_tendsto hv (hb _ hu)⟩
  intro a ha
  obtain ⟨d,hd,he⟩ := flow_near (hs _ (hp a ha)) (ho _ (hp a ha))
  refine ⟨d,hd,?_⟩
  filter_upwards [he] with b h
  obtain ⟨w,hw,G⟩ := h
  intro t z hz hb'
  obtain ⟨ht',hz,H⟩ := hz
  have hj : FlowPiece F P (t+d) (splice z w t) :=
    H.link (by rw [add_sub_cancel_left];exact G) (hw.trans hb'.symm)
  have hu : splice z w t 0 = x := (before z w ht'.1).trans hz
  rcases le_total T (t+d) with h₁|h₁
  · exact Or.inl ⟨_,hu,hj.prefix h₁⟩
  exact Or.inr ⟨_,⟨add_nonneg ht'.1 hd.le,h₁⟩,hu,hj⟩

end ThreeBody.Release
