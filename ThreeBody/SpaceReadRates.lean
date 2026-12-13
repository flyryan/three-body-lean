module

public import ThreeBody.SpaceReadCases

/-! # Rational transversality checks for each choice of the colliding pair -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Reading
open Arithmetic Horizon.Shared
open Enclosures hiding Point
variable {M : Masses} {e s u t : ℝ} {z : ℝ → Phase} {A B I : Sphere}
  {q l r : ℚ} {m n j k : ℕ} {c : Circuit.Plan} {d : Input}
  {v : ℝ → Sphere} {w : Array Point}

open Examples

set_option maxHeartbeats 2400000 in
lemma binary₁_test : binary₁.test 0 = true := by decide +kernel

theorem binary₁_isolated : Isolated masses₁ (-2) 0 (pack first 0) :=
  Seed.isolated binary₁_spec binary₁_test

set_option maxHeartbeats 2400000 in
lemma binary₂_test : binary₂.test 1 = true := by decide +kernel

theorem binary₂_isolated : Isolated masses₂ 0 1 (pack second 0) :=
  Seed.isolated binary₂_spec binary₂_test

set_option maxHeartbeats 2400000 in
lemma binary₃_test : binary₃.test 2 = true := by decide +kernel

theorem binary₃_isolated : Isolated masses₃ 3 2 (pack third 0) :=
  Seed.isolated binary₃_spec binary₃_test

end Reading

end ThreeBody.Space
