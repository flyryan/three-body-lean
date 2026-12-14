module

public import ThreeBody.SpatialRibbonAlias

/-! # Known omissions and arbitrary hidden errors in one report -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Newton.Ribbon.SevenRun
open ThreeBody.Release

variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {x l t y : ℝ} {r : ℚ} {m n : ℕ} {ws : List Piece}

open Recover

/-- The retained slots are known. Up to k of them may be arbitrarily
wrong, with absolute error at most ρ in every other retained slot. -/
def Fits (s : Finset Index) (k : ℕ) (ρ : ℝ) (f u : Index → ℝ) : Prop :=
  ∃ bad : Finset Index, bad.card ≤ k ∧ ∀ i ∈ s, i ∉ bad → |f i-u i| ≤ ρ

variable {s : Finset Index} {k l₀ : ℕ} {u v f : Index → ℝ} {ρ σ : ℝ}

theorem common_good (h : Fits s k ρ f u) (h' : Fits s l₀ σ f v)
    (hs : k+l₀+2 ≤ s.card) :
    ∃ i j : Index, i ≠ j ∧ max |u i-v i| |u j-v j| ≤ ρ+σ := by
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨B,hB,hb⟩ := h'
  have ht : 1 < (s \ (A ∪ B)).card := by
    have hu := A.card_union_le B
    have hl := Finset.le_card_sdiff (A ∪ B) s
    omega
  have hh (i) (hi : i ∈ s \ (A ∪ B)) : |u i-v i| ≤ ρ+σ := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hi
    have h₃ := ha i h₁ (fun e => h₂ (Finset.mem_union.mpr (.inl e)))
    have h₄ := hb i h₁ (fun e => h₂ (Finset.mem_union.mpr (.inr e)))
    rw [abs_sub_comm] at h₃
    exact (abs_sub_le _ (f i) _).trans (add_le_add h₃ h₄)
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp ht
  exact ⟨i,j,hij,max_le (hh _ hi) (hh _ hj)⟩

/-- If two physical rows agree in one retained slot, an adversary can
divide the remaining slots between the two rows. -/
theorem splice {i : Index} (h : u i = v i) (hs : (s.erase i).card ≤ k+l₀) :
    ∃ f, Fits s k 0 f u ∧ Fits s l₀ 0 f v := by
  obtain ⟨A,ha,hA⟩ := Finset.exists_subset_card_eq (min_le_right k (s.erase i).card)
  let f := fun j => if j ∈ A then v j else u j
  refine ⟨f,⟨A,hA.le.trans (min_le_left _ _),?_⟩,s.erase i \ A,?_,?_⟩
  · intro j _ hj
    simp [f,hj]
  · rw [Finset.card_sdiff_of_subset ha,hA]
    omega
  intro j hj hj'
  by_cases hji : j = i
  · subst j
    simp [f,h]
  have hm : j ∈ A := by
    by_contra hn
    exact hj' (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hji,hj⟩,hn⟩)
  simp [f,hm]

end ThreeBody.Space.Newton.Ribbon.SevenRun
