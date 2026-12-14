module

public import ThreeBody.SpatialRibbonReports

/-! # How many lost and incorrect measurements permit exact identification? -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Newton.Ribbon.SevenRun
open ThreeBody.Release

variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {x l t y : ℝ} {r : ℚ} {m n : ℕ} {ws : List Piece}

open Recover
variable {W : Triple3} {a b : ℝ} {u v f : Index → ℝ}
  {s : Finset Index} {k l₀ : ℕ} {ρ σ : ℝ}

theorem Measurements.diameter_of_fits (hu : Measurements M Q W a u)
    (hv : Measurements M Q W b v) (h : Fixed inputRadius M Q W)
    (ok : certified ws = true) (ha : |a| ≤ 2) (hb : |b| ≤ 2)
    (hs : k+l₀+2 ≤ s.card) (h₀ : Fits s k ρ f u) (h₁ : Fits s l₀ σ f v) :
    |a-b| ≤ 75012032*(ρ+σ) := by
  obtain ⟨i,j,hij,hij'⟩ := common_good h₀ h₁ hs
  have ht := (hu.pair hv h ok ha hb hij).1.trans hij'
  linarith only [ht]

/-- Sharpness holds for any choice of the retained labels, even if a
single known slot is left. The multipliers differ by more than one. -/
theorem Fixed.hide (h : Fixed inputRadius M Q W)
    (ok : certified ws = true) (hs : s.card < k+l₀+2) :
    ∃ a b : ℝ, |a| ≤ 2 ∧ |b| ≤ 2 ∧ 1 < b-a ∧
      ∃ u v f : Index → ℝ, Measurements M Q W a u ∧ Measurements M Q W b v ∧
        Fits s k 0 f u ∧ Fits s l₀ 0 f v := by
  have ht : ∃ i : Index, (s.erase i).card ≤ k+l₀ := by
    by_cases hh : s = ∅
    · exact ⟨0,by simp [hh]⟩
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hh
    refine ⟨i,?_⟩
    rw [Finset.card_erase_of_mem hi]
    omega
  obtain ⟨i,hi⟩ := ht
  obtain ⟨a,b,ha,hb,hl,hr,u,v,hu,hv,hi'⟩ := h.one ok i
  obtain ⟨g,hf,hg⟩ := splice hi' hi
  exact ⟨a,b,ha,hb,by linarith,u,v,g,hu,hv,hf,hg⟩

def Identifies (M : Masses) (Q W : Triple3) (s : Finset Index) (k : ℕ) : Prop :=
  ∀ (a b : ℝ) (u v f : Index → ℝ), |a| ≤ 2 → |b| ≤ 2 →
    Measurements M Q W a u → Measurements M Q W b v →
    Fits s k 0 f u → Fits s k 0 f v → a = b

/-- Necessary and sufficient, for each set of retained entries. -/
theorem Fixed.identifies_iff (h : Fixed inputRadius M Q W)
    (ok : certified ws = true) (s : Finset Index) (k : ℕ) :
    Identifies M Q W s k ↔ 2*k+2 ≤ s.card := by
  constructor
  · intro hi
    by_contra! he
    obtain ⟨a,b,ha,hb,hab,u,v,f,hu,hv,h₀,h₁⟩ := h.hide ok
      (show s.card < k+k+2 by omega)
    have hx := hi a b u v f ha hb hu hv h₀ h₁
    linarith only [hx,hab]
  intro he a b u v f ha hb hu hv h₀ h₁
  have hg := hu.diameter_of_fits hv h ok ha hb (by omega) h₀ h₁
  rwa [add_zero,mul_zero,abs_nonpos_iff,sub_eq_zero] at hg

theorem Fixed.tradeoff (h : Fixed inputRadius M Q W)
    (ok : certified ws = true) (s : Finset Index) (k : ℕ) :
    Identifies M Q W s k ↔ 14 - s.card + 2*k ≤ 12 := by
  rw [h.identifies_iff ok]
  have ht : s.card ≤ 14 := s.card_le_univ.trans (by decide)
  omega

end ThreeBody.Space.Newton.Ribbon.SevenRun
