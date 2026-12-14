module

public import ThreeBody.SpatialRibbonAmbiguous
public import ThreeBody.SpaceNewtonDecodeLimit

/-! # Recovering the launch multiplier from the physical events -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Newton.Ribbon.SevenRun
open ThreeBody.Release

variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {x l t y : ℝ} {r : ℚ} {m n : ℕ} {ws : List Piece}

open Recover
variable {τ : Fin 7 → ℝ} {η : ℝ} {f : Index → ℚ} {i j : Index}

noncomputable def measure (F : ℝ → Triple3) (τ : Fin 7 → ℝ) :=
  Recover.reading τ (Nominal.readings F τ)

lemma half_unit (hl : |l| ≤ 2) : |l/2| ≤ 1 := by
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

/-- Specify the two slots. The calculation ignores all the other entries. -/
theorem Record.two_readings (h : Record F (l/2) τ) (hl : |l| ≤ 2) (hij : i ≠ j)
    (hi : |(f i:ℝ) - measure F τ i| ≤ η) (hj : |(f j:ℝ) - measure F τ j| ≤ η) :
    |(two f i j:ℝ) - l| ≤ 7/10^19 + 75012000*η := by
  have hh := two_ok hij (half_unit hl) h.estimates hi hj
  rwa [show 2*(l/2) = l by ring] at hh

/-- The eight trusted entries need not be identified. -/
theorem Record.recover (h : Record F (l/2) τ) (hl : |l| ≤ 2)
    (hf : Consistent 8 η f (measure F τ)) :
    |(Recover.decode f:ℝ) - l| ≤ 7/10^19 + 75012000*η := by
  have hh := six_errors (half_unit hl) h.estimates hf
  rwa [show 2*(l/2) = l by ring] at hh

/-- A true physical measurement row, possibly with errors in the
initial masses, positions, velocities and strength of gravity. -/
structure Observed (r : ℚ) (l : ℝ) (u : Index → ℝ) : Prop where
  limit : |l| ≤ 2
  realization : ∃ M Q V D F τ, Inputs (r:ℝ) l M Q V ∧ MaximalFlight M Q V D F ∧
    Icc (0:ℝ) 12 ⊆ D ∧ Record F (l/2) τ ∧ u = measure F τ

theorem Observed.recover {u : Index → ℝ} (h : Observed r l u)
    (hf : Consistent 8 η f u) :
    |(Recover.decode f:ℝ) - l| ≤ 7/10^19 + 75012000*η := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hh,rfl⟩ := h.realization
  exact hh.recover h.limit hf

theorem attainable (hm : 0 < m) (hr : r ∈ Icc (0:ℚ) (1/65536))
    (ok : verify m r ws = true) (hl : |l| ≤ 2) : ∃ u, Observed r l u := by
  obtain ⟨D,F,H,hh,_⟩ := answer hm hr.2 ok hl (Inputs.exact l hr.1)
  obtain ⟨τ,ht,_⟩ := hh.unique
  exact ⟨measure F τ,hl,_,_,_,D,F,τ,Inputs.exact l hr.1,H,hh.domain,ht,rfl⟩

end ThreeBody.Space.Newton.Ribbon.SevenRun
