module

public import LineJet.Tests

@[expose] public section
noncomputable section
namespace LineJet
open scoped Matrix Classical

namespace Test

def flat (E : Env) : ℝ := -((40*E 13-97*E 17+4*E 19)*E 37+(114*E 29-16*E 31+160*E 43)*1)

def quad0 (E : Env) : ℝ :=
  -26950*E 37^2
  +43120*E 41

def quad1 (E : Env) : ℝ :=
  -9800*E 13*E 37
  -6160*E 17*E 37
  +1120*E 19*E 37
  +31920*E 29
  -4480*E 31
  -39200*E 43

def quad2 (E : Env) : ℝ :=
  26838*E 13*E 17
  -1428*E 13*E 19
  +4010*E 17^2
  -332*E 17*E 19
  +18*E 19^2

def cubic0 (E : Env) : ℝ :=
  -7889000*E 37^3
  +18933600*E 37*E 41
  -12622400*E 47*1^2

def cubic1 (E : Env) : ℝ :=
  -9261000*E 13*E 37^2
  +13582800*E 13*E 41
  -12348000*E 23*1^2
  -5997600*E 17*E 37^2
  +12065760*E 17*E 41
  +308700*E 19*E 37^2
  -493920*E 19*E 41
  -3087000*E 29*E 37
  -6174000*E 43*E 37

def cubic2 (E : Env) : ℝ :=
  605640*E 13*E 17*E 37
  -35280*E 13*E 19*E 37
  -2793000*E 13*E 29
  +493920*E 13*E 31
  -2579640*E 17^2*E 37
  +295050*E 17*E 19*E 37
  +6741000*E 17*E 29
  -1096200*E 17*E 31
  -3163440*E 17*E 43
  +1260*E 19^2*E 37
  -218400*E 19*E 29
  -5040*E 19*E 31
  +352800*E 19*E 43

def cubic3 (E : Env) : ℝ :=
  -4974921*E 13^2*E 17
  +333396*E 13^2*E 19
  +4017552*E 13*E 17^2
  -602889*E 13*E 17*E 19
  +15372*E 13*E 19^2
  -1090791*E 17^3
  +171687*E 17^2*E 19
  -7446*E 17*E 19^2
  +72*E 19^3

def quadratic (E : Env) := quad0 E+quad1 E*E 5+quad2 E*E 5^2
def cubic (E : Env) := cubic0 E+cubic1 E*E 5+cubic2 E*E 5^2+cubic3 E*E 5^3

def shift (E : Env) := -E 37/4+E 5*(3*E 19-108*E 17)/140
def rate (E : Env) := E 5*(391/2016*E 13+95/96*E 17-43/2016*E 19) +
    25/18*shift E + 5/36*E 37

end Test

end LineJet
