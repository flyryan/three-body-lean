module

public import ThreeBody.SpaceFlyoutBands

/-! # Deciding the rounded size comparison with rational arithmetic -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Ejection
open Detection (outerRadius innerRadius gravity rho slope height)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}

/-- Exact rational comparison of two possibly rounded observations.
n and L are conservative upper bounds. The earlier diameter a and
the elapsed time U are upper bounds. The later diameter b is a lower
bound. All five numbers must be positive. -/
def compareSizes (n L a b U : ℚ) : Bool :=
  let x := (max 0 (a-2*L))^3
  let y := 9/2*n*U^2
  let z := (b-3*L)^3
  decide (0 < n ∧ 0 < L ∧ 0 < a ∧ 0 < b ∧ 0 < U ∧
    0 < z-x-y ∧ 4*x*y < (z-x-y)^2)

lemma compare_iff (n L a b U : ℚ) :
    compareSizes n L a b U = true ↔
      0 < n ∧ 0 < L ∧ 0 < a ∧ 0 < b ∧ 0 < U ∧ Growth n L a b U := by
  simp only [compareSizes,decide_eq_true_eq,Growth]
  rw [show (9:ℝ)/2 = ((9/2:ℚ):ℝ) by norm_num]
  norm_cast

/-- A finite observational report, with no label, velocity, or
inner-distance hypothesis on either of the measured triangles. -/
theorem compare_sound {n l a b U : ℚ} (i : compareSizes n l a b U = true)
    (A : MaximalFlight M Q V D f)
    (hn : M.G*M.total ≤ (n:ℝ))
    (he : weight M ≤ -M.energyOf Q V * (l:ℝ))
    (hs : s ∈ D) (ht : t ∈ D) (hst : s < t)
    (ha : diameter (f s) ≤ (a:ℝ)) (hb : (b:ℝ) ≤ diameter (f t))
    (hu : t-s ≤ (U:ℝ)) : AnyExit D f := by
  obtain ⟨_,hl,_,_,_,hg⟩ := (compare_iff ..).mp i
  have hh : 0 < (l:ℝ) := by exact_mod_cast hl
  exact hg.escape (journey A) ⟨hh,(div_le_iff₀ hh).mpr he⟩ hn hs ht hst ha hb hu

/-- One unit of additional rounding of the later diameter makes
this particular sufficient comparison inconclusive. -/
theorem rounding :
    compareSizes (13/4) (17/4) 25 47 33 = true ∧
    compareSizes (13/4) (17/4) 25 46 33 = false := by decide +kernel

/-- Exact equality, a step below it, and a tiny positive margin. -/
theorem strict_test :
    compareSizes 2 1 2 12 9 = false ∧
    compareSizes 2 1 2 (12-1/10^30) 9 = false ∧
    compareSizes 2 1 2 (12+1/10^30) 9 = true := by decide +kernel

end Ejection
end Tidal

end ThreeBody.Space
