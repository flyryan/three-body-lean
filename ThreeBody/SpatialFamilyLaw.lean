module

public import ThreeBody.SpatialFamilyProducts
public import ThreeBody.SpaceNewtonTightNearby

/-! # Including all allowable products in one real 22-coordinate box -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Family
open Enclosures.TestFlight (problem)
variable {M : Masses} {Q V X Y : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {a r : ℝ} {ε δ : ℚ}

def gravityLaw := laws (problem 1)

lemma reference : gravityLaw.Matches Seven.masses := by
  norm_num [Law.Matches,gravityLaw,laws,problem,Seven.masses]

lemma Parameters.near (hp : Parameters (ε:ℝ) M) (he : ε ≤ 1/65536) :
    Tight.Nearby gravityLaw (7*ε) M := by
  have hh : (ε:ℝ) ≤ 1/65536 := by simpa using (Rat.cast_le (K := ℝ)).mpr he
  simpa [Tight.Nearby,gravityLaw,laws,problem] using hp.products hh

/-- Every coordinate and every physical constant may vary independently,
including on the boundary of its real interval. -/
structure Cube (r : ℝ) (M : Masses) (Q V : Triple3) : Prop where
  data : Data r Q V
  constants : Parameters r M

lemma center (hr : 0 ≤ r) : Cube r Seven.masses Seven.initial (Seven.velocities 1) :=
  ⟨Data.central hr,Parameters.fixed hr⟩

theorem Cube.unique (h : Cube (ε:ℝ) M Q V) (hr : ε ≤ 1/65536) :
    ∃! F, MaximalFlight M Q V univ F := by
  have hε : (ε:ℝ) ≤ 1/65536 := by simpa using (Rat.cast_le (K := ℝ)).mpr hr
  exact h.data.solves h.constants hε hε

end Newton.Family

end ThreeBody.Space
