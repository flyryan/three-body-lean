module

public import ThreeBody.SpatialFlybyCheck

/-! # Kernel checks of incorrect data and reports -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Flythrough
open Enclosures

def incorrect : List (List Report) :=
  [[],[first],[second],[first,first,second],[first,second,second],[second,first],
   [{first with label := .bc}, second],
   [first, {second with label := .ab}],
   [{first with left := 460/10^8, right := 480/10^8}, second],
   [first, {second with lower := 590/1000, upper := 595/1000}]]

-- Reject changed event content at fixed trajectory.
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 5000 in
theorem reject_reports : incorrect.length = 10 ∧
    ∀ x ∈ incorrect, count (origin input) path x = false := by
  decide +kernel

def bad : List Problem :=
  [{input with V := (0,0,0)}, {input with X := (0,input.X.2)},
   {input with g := 0}, {input with b := -4}]

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5000 in
theorem reject_changes : bad.length = 4 ∧
    ∀ p ∈ bad, (verify p (17/10^6) (9/20) (1/1000) 2 path).isSome = false := by
  decide +kernel

end Newton.Flythrough

end ThreeBody.Space
