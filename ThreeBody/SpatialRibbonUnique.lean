module

public import ThreeBody.SpatialRibbonRecord

/-! # Seven distinct times and one pair at each time -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Newton.Ribbon.SevenRun
open ThreeBody.Release

variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {x l t y : ℝ} {r : ℚ} {m n : ℕ} {ws : List Piece}

variable {τ σ : Fin 7 → ℝ}

lemma Record.range_eq (h : Record F x τ) :
    range τ = {t | ∃ i, t ∈ Icc (0:ℝ) 12 ∧ Visit F i t} := by
  ext t
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_, (h.exact_iff _ _).mpr ⟨i,rfl,rfl⟩⟩
  rintro ⟨i,hi⟩
  obtain ⟨j,_,hj⟩ := (h.exact_iff _ _).mp hi
  exact ⟨j,hj⟩

theorem Record.unique (h : Record F x τ) (g : Record F y σ) : τ = σ :=
  h.ordered.eq_of_range_eq g.ordered (h.range_eq.trans g.range_eq.symm)

theorem Record.number (h : Record F x τ) :
    {t | ∃ i, t ∈ Icc (0:ℝ) 12 ∧ Visit F i t}.ncard = 7 := by
  rw [← h.range_eq,Set.ncard_range_of_injective h.ordered.injective]
  simp

lemma Record.at_time (h : Record F x τ) (i : Pair) (j : Fin 7) :
    Visit F i (τ j) ↔ i = (Nominal.proposed j).label := by
  constructor
  · intro hi
    obtain ⟨k,hk,ht⟩ := (h.exact_iff _ _).mp ⟨Ioo_subset_Icc_self (h.inside j),hi⟩
    rwa [h.ordered.injective ht,eq_comm] at hk
  rintro rfl
  exact ((h.exact_iff _ _).mpr ⟨j,rfl,rfl⟩).2

theorem pair (j : Fin 7) : (Nominal.proposed j).label =
    if j.val%2 = 0 then Pair.bc else Pair.ac := by
  fin_cases j <;> rfl

end ThreeBody.Space.Newton.Ribbon.SevenRun
