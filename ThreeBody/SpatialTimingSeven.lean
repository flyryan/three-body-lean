module

public import ThreeBody.SpaceNewtonSurfaceSeven

/-! # The fourteen threshold crossings for the original 478 steps -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Extended
open Enclosures.TestFlight (problem)

def coarsePorts (u v : ℕ) : Surface.Ports :=
  ⟨((u:ℚ)-1)/10^19,((u:ℚ)+1)/10^19,((v:ℚ)-1)/10^19,((v:ℚ)+1)/10^19⟩

def clock12 : Fin 7 → Surface.Ports :=
  ![coarsePorts 17997377915039830133 19589798866211429897,
    coarsePorts 29768757942338630061 30718957483068054440,
    coarsePorts 37120013455042626886 38891229673294077259,
    coarsePorts 67946349888754709300 70008119553234261705,
    coarsePorts 86822545784724704825 88372564074089042211,
    coarsePorts 98581440432922980594 100677239883037994688,
    coarsePorts 115056849840938613011 117180331480122383114]

theorem clock12_ordered : Surface.arranged records stops clock12 = true := by decide +kernel

def profile12 (gs : List Panel) := Surface.sevenWith clock12 gs

theorem schedule12 {gs : List Panel} {b : Box} (h : profile12 gs = some b) :
    ∃! F, SevenResult F b ∧
      (∃ a u d : Fin 7 → ℝ, Surface.Profile F 0 12 records clock12 a u d) ∧
      (Surface.contacts F 0 12).ncard = 14 ∧ (Surface.events F 0 12).ncard = 21 :=
  Surface.seven_complete h

end Newton.Extended

end ThreeBody.Space
