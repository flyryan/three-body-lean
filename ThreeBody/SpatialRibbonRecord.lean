module

public import ThreeBody.SpatialRibbonTable

/-! # Tying the seven physical minima to the fourteen published estimates -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Newton.Ribbon.SevenRun
open ThreeBody.Release

variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {x l t y : ℝ} {r : ℚ} {m n : ℕ} {ws : List Piece}

/-- All seven predicted times and distances, evaluated on the physical
motion. These are local minima strictly below 0.6, including the assertion
that there are no other such minima between time zero and time twelve. -/
structure Record (F : ℝ → Triple3) (x : ℝ) (τ : Fin 7 → ℝ) : Prop where
  ordered : StrictMono τ
  inside : ∀ i, τ i ∈ Ioo 0 12
  exact_iff : ∀ i t, (t ∈ Icc (0:ℝ) 12 ∧ Visit F i t) ↔
    ∃ j, (Nominal.proposed j).label = i ∧ τ j = t
  estimates : Seven.Within x τ (Nominal.readings F τ)
  fifth : ∀ i, i ≠ 4 → Nominal.readings F τ 4 < Nominal.readings F τ i

variable {τ : Fin 7 → ℝ}

lemma row_spec (hm : 0 < m) (i : Fin 7) (h : (target m i).Meets (units m) F x (τ i)) :
    (Seven.data i).time.encloses x (τ i) ∧
    (Seven.data i).distance.encloses x (Nominal.readings F τ i) := by
  have ht := h.time
  have hd := h.dist
  simp only [target,scaled_eq hm,tolerance_eq] at ht hd
  exact ⟨ht,hd⟩

theorem translate (hm : 0 < m) (hx : |x| ≤ 1)
    {σ : Fin (targets m).length → ℝ}
    (h : Listing (units m) F x 0 12 (targets m) σ) : ∃ τ, Record F x τ := by
  let τ := fun i : Fin 7 => σ (i.cast (count m).symm)
  have ht : ∀ i, (target m i).Meets (units m) F x (τ i) := by
    intro i
    rw [←at_index]
    exact h.correct _
  have he : Seven.Within x τ (Nominal.readings F τ) := fun i => row_spec hm i (ht i)
  have hw := Seven.table hx he
  refine ⟨τ,hw.2.1,fun i => (hw.1 i).1,?_,he,hw.2.2⟩
  intro i t
  constructor
  · rintro ⟨hs,hv⟩
    obtain ⟨j,hj,hj'⟩ := h.complete t hs i hv
    refine ⟨j.cast (count m),?_,?_⟩
    · change (target m (j.cast (count m))).label = i
      rw [← at_index]
      exact hj
    exact hj'
  rintro ⟨j,rfl,rfl⟩
  exact ⟨Ioo_subset_Icc_self (hw.1 j).1,(ht j).visit⟩

end ThreeBody.Space.Newton.Ribbon.SevenRun
