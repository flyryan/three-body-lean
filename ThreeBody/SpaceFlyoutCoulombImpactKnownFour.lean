module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownCross

/-! # All four attainable least orders at fixed masses and gravity. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Flyout (innerMass outerMass inner_pos outer_pos)
open BoundedPair (binding binding_pos)
open RadialPhase (instant pairing)
open Detection (rho innerRadius outerRadius positive_gravity)
namespace Impact
variable {u h τ κ μ α β σ γ₀ η δ ι ω ε c₀ a₀ c₁ α₀ α₁ β₀ β₁ : ℝ}
  {q p q₁ p₁ ψ ρ ν ψ₁ F G φ : ℝ → ℝ}
  {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {Q' V' : Triple3} {z : ℝ → Phase}
variable {c₂ c₃ s₀ s₁ s₂ s₃ ξ ζ χ η₀ : ℝ}
open Flyout (left right)
open Multipole
namespace ContactSeries
namespace Resolution

/-- Both upper and lower bounds hold on a full rectangle of mass ratios.
Gravity is unrestricted. The contact label is not part of the data. -/
theorem Middle.iff (h : Middle M) (n : ℕ) : Suffices M n ↔ 18≤n := by
  refine ⟨fun he => ?_,Suffices.raise h.upper⟩
  obtain ⟨ha,hb⟩ := large_first (h.tail.2.trans (by norm_num))
  obtain ⟨_,_,j⟩ := Locator.witness (curvature_pos M) (split_contains h.lobe) h.contains
  have hl := j.admits (by linarith only [h.lobe.1])
  by_contra! hn
  exact (first_mass ha hb (by decide : 16≤17) (by decide)).mp
    (he.raise (by omega)) hl

theorem Middle.many (hc : 59*M.m₂=41*M.m₃)
    (hb : 69*(M.m₂+M.m₃)≤M.m₁) (ht : M.m₁≤73*(M.m₂+M.m₃)) : Middle M := by
  constructor
  · norm_num [shares hc]
  rw [offset_formula,mem_Icc,le_div_iff₀ M.h₁,div_le_iff₀ M.h₁]
  constructor <;> linarith only [hb,ht,M.h₂,M.h₃]

/-- Concrete integer masses, with arbitrary gravity. -/
theorem cutoff_eighteen (G : ℝ) (hG : 0<G) (n : ℕ) :
    Suffices ⟨7000,41,59,G,by norm_num,by norm_num,by norm_num,hG⟩ n ↔ 18≤n := by
  apply Middle.iff
  apply Middle.many <;> norm_num

theorem all_cutoffs (G : ℝ) (hG : 0<G) (k : ℕ) :
    (∃ M : Masses, M.G=G ∧ ∀ n, Suffices M n ↔ k≤n) ↔
      k=16 ∨ k=18 ∨ k=19 ∨ k=20 := by
  constructor
  · rintro ⟨M,_,h⟩
    have hl : Suffices M k := (h k).mpr le_rfl
    rcases mass_list M with h₀|h₀|h₀|h₀
    · have := (h₀ k).mp hl
      have := (h 16).mp ((h₀ 16).mpr le_rfl)
      omega
    · have := (h₀ k).mp hl
      have := (h 18).mp ((h₀ 18).mpr le_rfl)
      omega
    · have := (h₀ k).mp hl
      have := (h 19).mp ((h₀ 19).mpr le_rfl)
      omega
    · have := (h₀ k).mp hl
      have := (h 20).mp ((h₀ 20).mpr le_rfl)
      omega
  rintro (rfl|rfl|rfl|rfl)
  · refine ⟨⟨3,4,5,G,by norm_num,by norm_num,by norm_num,hG⟩,rfl,fun _ => ?_⟩
    apply sixteen_iff
    apply range_of_bounds <;> norm_num
  · exact ⟨⟨7000,41,59,G,by norm_num,by norm_num,by norm_num,hG⟩,rfl,cutoff_eighteen G hG⟩
  · obtain ⟨M,h,_,j⟩ := cutoff_nineteen G hG
    exact ⟨M,h,j⟩
  obtain ⟨M,h,_,_,j⟩ := worst_masses G hG
  exact ⟨M,h,j⟩

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
