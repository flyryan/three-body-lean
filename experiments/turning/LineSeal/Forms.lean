module

public import LineSeal.Data

@[expose] public section
namespace LineSeal
noncomputable section
open Pair

set_option maxRecDepth 6500
set_option maxHeartbeats 6500000

/- Positive integer scales of the three width and four eighth-row coefficients. -/
def wc : Pair :=
  7200*x41 + 4800*x37^2

def wb : Pair :=
  4800*x43 + 1600*xn*x37 - 1600*x37*normN

def wa : Pair :=
  -7*xk^2 + 44*xn*xk + 88*xn^2 + 160*xk*normN - 1860*xn*normN

def gd : Pair :=
  302400*x47 + 504000*x37*x41 + 224000*x37^3

def gj : Pair :=
  -432000*x113 + 648000*x59 - 288000*x37*x43 - 288000*x31*x37 + 792000*x29*x37 - 432000*x23 + 75600*xk*x41
  + 98400*xk*x37^2 - 309600*xn*x41 - 518400*xn*x37^2 + 648000*x41*normN + 480000*x37^2*normN

def gf : Pair :=
  -48600*x97 - 38880*xk*x43 - 15120*xk*x31 + 33480*xk*x29 + 5040*xk^2*x37 + 144000*xn*x43 + 16200*xn*x31 -
  32400*xn*x29 - 40680*xn*xk*x37 + 69600*xn^2*x37 + 12960*xk*x37*normN - 48000*xn*x37*normN

def gk : Pair :=
  54*xk^3 - 366*xn*xk^2 - 6627*xn^2*xk + 39699*xn^3 - 468*xk^2*normN + 24288*xn*xk*normN -
  127905*xn^2*normN - 8820*xk*normN^2 + 103770*xn*normN^2


def negConst : Pair := -wc
def disc : Pair := 4*wa*wc-wb^2
def linear : Pair := 6*site*normN*wc-stepB*wb
def endValue : Pair := -(6*site*normN)^2*wc+6*site*normN*stepB*wb-stepB^2*wa
def slope : Pair := wb
def quad : Pair := -gf
def unitTerm : Pair := gj
def freeTerm : Pair := -gd
def lead : Pair :=
  -(stepB^3*gk+6*site*normN*stepB^2*gf+(6*site*normN)^2*stepB*gj+(6*site*normN)^3*gd)

end

end LineSeal
