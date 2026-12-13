module

public import ThreeBody.SpatialFlybyResult

/-! # Unconditional enumeration of the turns in physical time -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Flythrough
open Enclosures
variable {D : Set ℝ} {F : ℝ → Triple3}

/-- A report-free description of all the local minima below the threshold. -/
def TwoTurns (F : ℝ → Triple3) : Prop :=
  ∃ t₁ t₂ : ℝ,
    t₁ ∈ Ioo (448 / 10^8 : ℝ) (452 / 10^8) ∧
    t₂ ∈ Ioo (1248 / 10^8 : ℝ) (1252 / 10^8) ∧
    distance F .ab t₁ ∈ Ioo (565/1000 : ℝ) (585/1000) ∧
    distance F .ac t₂ ∈ Ioo (565/1000 : ℝ) (585/1000) ∧
    ∀ p t, (t ∈ Ioo (0:ℝ) stopTime ∧ distance F p t < 3/5 ∧
      IsLocalMin (distance F p) t) ↔ (p = .ab ∧ t = t₁) ∨ (p = .ac ∧ t = t₂)

theorem turns (hf : Confirmed D F) : TwoTurns F := by
  obtain ⟨τ,he⟩ := hf.visits
  have h₀ : first.Contains F (τ 0) := he.bounds (0 : Fin 2)
  have h₁ : second.Contains F (τ 1) := he.bounds (1 : Fin 2)
  simp only [Report.Contains,first,second] at h₀ h₁
  push_cast at h₀ h₁
  refine ⟨τ 0,τ 1,h₀.1,h₁.1,h₀.2,h₁.2,?_⟩
  intro p t
  change (t ∈ Ioo (0:ℝ) stopTime ∧ Visit F p t) ↔ _
  rw [he.exact_iff]
  constructor
  · rintro ⟨j,rfl,rfl⟩
    change Fin 2 at j
    fin_cases j
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨rfl,rfl⟩
  rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · exact ⟨(0 : Fin 2),rfl,rfl⟩
  · exact ⟨(1 : Fin 2),rfl,rfl⟩

/-- With the rational starting data fixed, every maximal solution agrees,
and the entire forecast is inside its time domain. -/
theorem from_input :
    ∃ D F, input.Flight valid D F ∧
      (∀ D' F', input.Flight valid D' F' → D' = D ∧ EqOn F' F D) ∧
      (∀ t ∈ Icc (0:ℝ) stopTime, t ∈ D ∧ Apart (F t) (9/20)) ∧
      TwoTurns F ∧ Set.ncard (connectedComponentIn (CloseTimes F 0 stopTime) ''
        CloseTimes F 0 stopTime) = 2 := by
  obtain ⟨D,F,hf⟩ := two_visits
  refine ⟨D,F,hf.flight,?_,hf.separation,turns hf,hf.components⟩
  intro E f H
  exact ⟨(hf.flight.unique H).1.symm,(hf.flight.unique H).2.symm⟩

end Newton.Flythrough

end ThreeBody.Space
