module

public import ThreeBody.SpatialRibbonPredictions

/-! # The fixed time-12 test for the entire closed family -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Newton.Ribbon.SevenRun
open ThreeBody.Release

variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {x l t y : ℝ} {r : ℚ} {m n : ℕ} {ws : List Piece}

open Recover

/-- Fixed settings for the 352-bit computation. The seven time and
distance polynomials are constructed from Seven.data inside Lean. -/
def tested (ws : List Piece) := stream (2^256) (1/2^256) ws

def inputRadius : ℚ := 1/2^256

lemma radius_spec : inputRadius ∈ Icc (0:ℚ) (1/65536) := by
  norm_num [inputRadius]

theorem proved (ok : tested ws = true) :
    verify (2^256) inputRadius ws = true := by
  rwa [tested,streaming (by positivity : 0 < (2:ℕ)^256)] at ok

/-- A single successful test covers all seven times and all seven distances
on the entire closed multiplier interval with independent input errors. -/
theorem physical_family (ok : tested ws = true) (hl : |l| ≤ 2)
    (h : Inputs (inputRadius:ℝ) l M Q V) :
    ∃ D F τ, MaximalFlight M Q V D F ∧ Result D F (l/2) ∧ Components F ∧
      Record F (l/2) τ ∧ Observed inputRadius l (measure F τ) := by
  obtain ⟨D,F,H,hf,hh⟩ := answer (by positivity) radius_spec.2 (proved ok) hl h
  obtain ⟨τ,ht,_⟩ := hf.unique
  exact ⟨D,F,τ,H,hf,hh,ht,Observed.from_inputs
    (by positivity) radius_spec.2 (proved ok) hl h H ht⟩

theorem all_speeds (ok : tested ws = true) (hl : |l| ≤ 2) :
    ∃ D F τ, MaximalFlight Seven.masses Seven.initial (Seven.velocities l) D F ∧
    Result D F (l/2) ∧ Components F ∧ Record F (l/2) τ ∧
    Observed inputRadius l (measure F τ) :=
  physical_family ok hl (Inputs.exact l radius_spec.1)

theorem one_ambiguous (ok : tested ws = true) (i : Index) :
    let p := (Nominal.proposed (row i)).label
    ∃ x ∈ Ioo (-1:ℝ) (-1/4), ∃ y ∈ Ioo (1/4:ℝ) 1, 1 < 2*y-2*x ∧
      ∃ w : ℝ, Witness Seven.masses Seven.initial (Seven.velocities (2*x)) i p w ∧
        Witness Seven.masses Seven.initial (Seven.velocities (2*y)) i p w :=
  ambiguity (by positivity) radius_spec (proved ok) i

end ThreeBody.Space.Newton.Ribbon.SevenRun
