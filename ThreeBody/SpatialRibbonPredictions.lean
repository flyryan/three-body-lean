module

public import ThreeBody.SpatialRibbonLimits
public import ThreeBody.SpaceNewtonDecodeBits

/-! # The cost and accuracy of predictions on the physical family -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Newton.Ribbon.SevenRun
open ThreeBody.Release

variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {x l t y : ℝ} {r : ℚ} {m n : ℕ} {ws : List Piece}

open Recover
variable {u : Index → ℝ} {a δ : ℚ}

theorem Observed.forward (h : Observed r l u) (ha : |(a:ℝ)| ≤ 2)
    (hd : |l-(a:ℝ)| ≤ (δ:ℝ)) (i : Index) :
    |u i - ((Recover.predict a δ i).center:ℝ)| ≤ ((Recover.predict a δ i).radius:ℝ) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hh,rfl⟩ := h.realization
  exact Recover.forward (half_unit h.limit) hh.estimates ha (by rwa [show 2*(l/2) = l by ring]) i

/-- All fourteen estimates together have an exact count of 168
multiply-add stages on rational numbers. This counts polynomial
evaluation, excluding the one-time verification of the family. -/
theorem Observed.budget (h : Observed r l u) (ha : |(a:ℝ)| ≤ 2)
    (hn : n ≤ 67) (hd : |l-(a:ℝ)| ≤ 1/2^n) :
    (∑ i : Index, (Recover.predict a (1/2^n) i).stages) = 168 ∧
      ∀ i : Index, |u i - ((Recover.predict a (1/2^n) i).center:ℝ)| ≤ 1/2^(n+13) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hh,rfl⟩ := h.realization
  exact ⟨count_all _ _,from_bits (half_unit h.limit) hh.estimates ha hn (by rwa [show 2*(l/2) = l by ring])⟩

/-- The exact pair of events to observe can be chosen after the run. -/
theorem Observed.pair {i j : Index} {η : ℝ} {f : Index → ℚ} (h : Observed r l u)
    (hij : i ≠ j) (hi : |(f i:ℝ)-u i| ≤ η) (hj : |(f j:ℝ)-u j| ≤ η) :
    |(Recover.two f i j:ℝ)-l| ≤ 7/10^19 + 75012000*η := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hh,rfl⟩ := h.realization
  exact hh.two_readings h.limit hij hi hj

end ThreeBody.Space.Newton.Ribbon.SevenRun
