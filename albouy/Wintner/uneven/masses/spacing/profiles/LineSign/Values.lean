module

public import LineSign.Residual

@[expose] public section
namespace LineSign

namespace Pencil
open Scheme
set_option maxHeartbeats 1900000
set_option maxRecDepth 3400

def flat := -((40*l-97*n+4*k)*r4+(114*h-16*j+160*z)*r)
def quad0 :=
  -26950*r4^2
  +43120*r5*r

def quad1 :=
  -9800*l*r4
  -6160*n*r4
  +1120*k*r4
  +31920*h*r
  -4480*j*r
  -39200*z*r

def quad2 :=
  26838*l*n
  -1428*l*k
  +4010*n^2
  -332*n*k
  +18*k^2

def cubic0 :=
  -7889000*r4^3
  +18933600*r4*r5*r
  -12622400*r6*r^2

def cubic1 :=
  -9261000*l*r4^2
  +13582800*l*r5*r
  -12348000*nt*r^2
  -5997600*n*r4^2
  +12065760*n*r5*r
  +308700*k*r4^2
  -493920*k*r5*r
  -3087000*h*r4*r
  -6174000*z*r4*r

def cubic2 :=
  605640*l*n*r4
  -35280*l*k*r4
  -2793000*l*h*r
  +493920*l*j*r
  -2579640*n^2*r4
  +295050*n*k*r4
  +6741000*n*h*r
  -1096200*n*j*r
  -3163440*n*z*r
  +1260*k^2*r4
  -218400*k*h*r
  -5040*k*j*r
  +352800*k*z*r

def cubic3 :=
  -4974921*l^2*n
  +333396*l^2*k
  +4017552*l*n^2
  -602889*l*n*k
  +15372*l*k^2
  -1090791*n^3
  +171687*n^2*k
  -7446*n*k^2
  +72*k^3


def barrier := 4*quad0*quad2-quad1^2

def shift := 3*v-1
def q0s := (quad0*shift+26*quad1)*shift+26^2*quad2
def q1s := -(quad1*shift+52*quad2)

def c0s := -(((cubic0*shift+26*cubic1)*shift+26^2*cubic2)*shift+26^3*cubic3)
def c1s := -((cubic1*shift+52*cubic2)*shift+3*26^2*cubic3)
def c2s := -(cubic2*shift+78*cubic3)
def c3s := -cubic3

end Pencil

end LineSign
