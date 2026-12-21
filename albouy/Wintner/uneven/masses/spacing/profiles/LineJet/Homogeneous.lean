module

public import LineJet.Forms
public import LineSign.Separation

@[expose] public section
noncomputable section
namespace LineJet
open scoped Matrix Classical

open LineSign LineSign.Pencil

/-- Coefficients of the force in normalized label coordinates.
All three higher terms can use the same scale without a sign assumption on it. -/
structure Values (E : Env) (U V : ℝ) : Prop where
  slow : atPoint U V Pencil.l=E 13
  inner : atPoint U V Pencil.n=E 17
  last : atPoint U V Pencil.k=E 19
  second : atPoint U V Pencil.nt=E 23
  pull : atPoint U V Pencil.z=E 43
  shear : atPoint U V Pencil.h=E 29
  spin : atPoint U V Pencil.j=E 31
  fourth : atPoint U V Pencil.r4=E 37*atPoint U V Pencil.r
  fifth : atPoint U V Pencil.r5=E 41*atPoint U V Pencil.r
  sixth : atPoint U V Pencil.r6=E 47*atPoint U V Pencil.r

variable {E : Env} {U V : ℝ}

namespace Values
variable (g : Values E U V)
include g
set_option maxHeartbeats 1700000
set_option maxRecDepth 2500

lemma flat_eq : atPoint U V Pencil.flat=Test.flat E * atPoint U V Pencil.r := by
  simp only [Pencil.flat, Test.flat, Read.neg, Read.sub, Read.add, Read.mul, Read.number,
    g.slow, g.inner, g.last, g.pull, g.shear, g.spin, g.fourth]
  push_cast
  ring

lemma quadratic_eq : quadratic U V (E 5*atPoint U V Pencil.r) =
    Test.quadratic E * (atPoint U V Pencil.r)^2 := by
  simp only [quadratic, Pencil.quad0, Pencil.quad1, Pencil.quad2,
    Test.quadratic, Test.quad0, Test.quad1, Test.quad2, Read.neg, Read.sub, Read.add, Read.mul, Read.pow, Read.number,
    g.slow, g.inner, g.last, g.pull, g.shear, g.spin, g.fourth, g.fifth]
  push_cast
  ring

lemma cubic_eq : cubic U V (E 5*atPoint U V Pencil.r) =
    Test.cubic E * (atPoint U V Pencil.r)^3 := by
  simp only [cubic, Pencil.cubic0, Pencil.cubic1, Pencil.cubic2, Pencil.cubic3,
    Test.cubic, Test.cubic0, Test.cubic1, Test.cubic2, Test.cubic3, Read.neg, Read.sub, Read.add, Read.mul, Read.pow, Read.number,
    g.slow, g.inner, g.last, g.second, g.pull, g.shear, g.spin, g.fourth, g.fifth, g.sixth]
  push_cast
  ring

end Values

end LineJet
