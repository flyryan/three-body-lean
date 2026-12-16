module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownArithmetic

/-! # Two homogeneous coordinates for the exceptional tests -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

variable {S : Type} [CommRing S]

/-- Here the two free parameters of the eliminant are t/x and y/(x z).
Keeping the two denominators separate allows both specializations at infinity. -/
def det (k x t : S) := 2268*x^3-450*t*x^2-50000*t^2*x+52500*k*t^3

def wide (k x t y z : S) :=
  z*(63*x^3-4215*t*x^2+(7575*k-7500)*t^2*x+4500*k*t^3) +
    y*(-63*x^2-375*t*x+525*k*t^2)

def thin (k x t y z : S) :=
  z*(2575*x^2-(7575*k+7500)*t*x+18000*k*t^2) + y*(125*x-525*k*t)

def norm (k x t y z : S) :=
  278784*(4*k-3)^3*t^4*wide k x t y z*det k x t*z^3 -
    25*(thin k x t y z)^2*y^2*x^4

def row4 (x t a n d : S) :=
  n*(-25900*t^2 + 15876*t*x) +
  a*(-77700*t + 15876*x) +
  d*(1680*t - 276*x)

def row5 (x t a n d : S) :=
  n*(23100*t^2 - 10032*t*x) +
  a*(-23100*t + 10032*x) +
  d*(-4620*t)

def row6 (k x t a n d : S) :=
  n*(6615*k*t^2 - 2250*t*x) +
  a*(6615*k*t - 750*x) +
  d*(5670*k*t - 2250*x)

def row7 (k x t a n d : S) :=
  n*(-13230*k*t^2 + 4500*t*x) +
  a*(13230*k*t - 4500*x) +
  d*(900*x)

def row8 (k x t a n d : S) :=
  a*n^2*(1010685173097600*k^2*t^5 - 1072085314154400*k*t^5 - 601840859337900*k*t^4*x -
      139131776857500*k*t^3*x^2 + 247231395765900*t^5 + 262681209308700*t^4*x +
      187208363160000*t^3*x^2 + 3112952148000*t^2*x^3 - 18340675257600*t*x^4) +
  a^2*n*(3368950576992000*k^2*t^4 - 3709648044648000*k*t^4 - 1200661080664500*k*t^3*x -
      139131776857500*k*t^2*x^2 + 1488887495140500*t^4 + 478911667279500*t^3*x +
      167419623735000*t^2*x^2 + 2616431604750*t*x^3 + 212160651300*x^4) +
  a*n*d*(-918804702816000*k^2*t^4 + 696368178324000*k*t^4 + 674389971801000*k*t^3*x +
      7505374622760*k*t^2*x^2 - 74380016529000*t^4 - 340225592452200*t^3*x -
      55139705744760*t^2*x^2 - 1972223390250*t*x^3 + 180967621770*x^4) +
  a^3*(1010685173097600*k^2*t^3 - 1039438034762400*k*t^3 - 165713037480900*k*t^2*x +
      7388747156700*k*t*x^2 + 87683513544900*t^3 + 236110869785700*t^2*x - 27621091789200*t*x^2) +
  a^2*d*(-918804702816000*k^2*t^3 + 801228245454000*k*t^3 + 187811495972100*k*t^2*x +
      2908922250780*k*t*x^2 - 67232155126500*t^3 - 190972730648700*t^2*x + 13616642304720*t*x^2) +
  a*d^2*(153134117136000*k^2*t^3 - 87760305360000*k*t^3 - 62997847321500*k*t^2*x +
      212558382036*k*t*x^2 - 23890055962500*t^3 + 47061247041900*t^2*x - 1246949239536*t*x^2) +
  n^3*(16323639696000*k*t^6 - 31957670007900*k*t^5*x + 7388747156700*k*t^4*x^2 -
      79773941110500*t^6 + 124488912611700*t^5*x - 34217338264200*t^4*x^2 + 947268533250*t^3*x^3
      + 212160651300*t^2*x^4) +
  n^2*d*(21302027838000*k*t^5 - 8349437891340*k*t^4*x + 2908922250780*k*t^3*x^2 +
      69096922303500*t^5 - 98282303044380*t^4*x + 20564436339720*t^3*x^2 - 1518085325250*t^2*x^3
      + 180967621770*t*x^4) +
  n*d^2*(-21313482372000*k*t^4 + 5860382100300*k*t^3*x + 212558382036*k*t^2*x^2 -
      15903304735500*t^4 + 24203301349500*t^3*x - 3040976929536*t^2*x^2 + 127372494600*t*x^3 -
      2185989390*x^4) +
  d^3*(4085553654000*k*t^3 + 266330298780*k*t^2*x + 4326098868*k*t*x^2 + 652211878500*t^3 -
      2133512215380*t^2*x - 74307109968*t*x^2)

def moving (k x t y z : S) :=
  let a := wide k x t y z
  let n := thin k x t y z
  let d := z*det k x t
  row4 x t a n d*row7 k x t a n d-row5 x t a n d*row6 k x t a n d

def quiet (k x t y z : S) :=
  row8 k x t (wide k x t y z) (thin k x t y z) (z*det k x t)

variable {K : Type} [CommRing K]

lemma map_det (φ : S →+* K) (k x t : S) :
    φ (det k x t) = det (φ k) (φ x) (φ t) := by
  simp only [det,map_add,map_sub,map_mul,map_pow,map_ofNat]

lemma map_wide (φ : S →+* K) (k x t y z : S) :
    φ (wide k x t y z) = wide (φ k) (φ x) (φ t) (φ y) (φ z) := by
  simp only [wide,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat]

lemma map_thin (φ : S →+* K) (k x t y z : S) :
    φ (thin k x t y z) = thin (φ k) (φ x) (φ t) (φ y) (φ z) := by
  simp only [thin,map_add,map_sub,map_mul,map_pow,map_ofNat]

lemma map_norm (φ : S →+* K) (k x t y z : S) :
    φ (norm k x t y z) = norm (φ k) (φ x) (φ t) (φ y) (φ z) := by
  simp only [norm,map_det,map_wide,map_thin,map_sub,map_mul,map_pow,map_ofNat]

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
