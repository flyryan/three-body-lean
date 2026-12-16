module

public import ThreeBody.SpaceRarityReciprocal
public import ThreeBody.SpaceRarityDiscard

/-! # Natural-number evaluation of the nine interval polynomials -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Hull

set_option maxHeartbeats 1500000

def bP3 (a N T D : Hull) : Hull :=
  D*(-1464120*T - 44982) + N*(D*T*(2969400*T - 1095444) + N*(D*T^2*(1834560*T - 3100230) +
    T*(T*(T*(11589480 - 8965530*T) - 379750) - 257055)) + T*(T*(4953900*T - 6181056) + 227850) +
    113460) + T*(772632 - 233730*T) + a*(D*(28224000*T - 1095444) + N*(D*T*(27756540 - 78233400*T)
    + T*(T*(6923700*T + 23178960) - 1139250) - 257055) + T*(-4454100*T - 6181056) +
    a*(D*(-23020200*T - 3100230) + T*(11589480 - 12634650*T)))

def bP4 (a N T : Hull) : Hull :=
  N*T*(15876 - 25900*T) + 1680*T + a*(15876 - 77700*T) - 276

def bP5 (a N T : Hull) : Hull :=
  N*T*(23100*T - 10032) - 4620*T + a*(10032 - 23100*T)

def bP6 (a N T D : Hull) : Hull :=
  5670*D + N*(6615*D*T - 2250*T) + a*(6615*D - 750) - 2250

def bP7 (a N T D : Hull) : Hull :=
  N*(-13230*D*T + 4500*T) + a*(13230*D - 4500) + 900

def bP8 (a N T D : Hull) : Hull :=
  D*(T*(4085553654000*T + 266330298780) + 4326098868) + N*(D*T*(T*(5860382100300 -
    21313482372000*T) + 212558382036) + N*(D*T^2*(T*(21302027838000*T - 8349437891340) +
    2908922250780) + N*(D*T^3*(T*(16323639696000*T - 31957670007900) + 7388747156700) +
    T^2*(T*(T*(T*(124488912611700 - 79773941110500*T) - 34217338264200) + 947268533250) +
    212160651300)) + T*(T*(T*(T*(69096922303500*T - 98282303044380) + 20564436339720) -
    1518085325250) + 180967621770)) + T*(T*(T*(24203301349500 - 15903304735500*T) - 3040976929536)
    + 127372494600) - 2185989390) + T*(T*(652211878500*T - 2133512215380) - 74307109968) +
    a*(D*(153134117136000*D*T + T*(-87760305360000*T - 62997847321500) + 212558382036) +
    N*(D*(-918804702816000*D*T^2 + T*(T*(696368178324000*T + 674389971801000) + 7505374622760)) +
    N*(D*(1010685173097600*D*T^3 + T^2*(T*(-1072085314154400*T - 601840859337900) -
    139131776857500)) + T*(T*(T*(T*(247231395765900*T + 262681209308700) + 187208363160000) +
    3112952148000) - 18340675257600)) + T*(T*(T*(-74380016529000*T - 340225592452200) -
    55139705744760) - 1972223390250) + 180967621770) + T*(T*(47061247041900 - 23890055962500*T) -
    1246949239536) + a*(D*(-918804702816000*D*T + T*(801228245454000*T + 187811495972100) +
    2908922250780) + N*(D*(3368950576992000*D*T^2 + T*(T*(-3709648044648000*T - 1200661080664500) -
    139131776857500)) + T*(T*(T*(1488887495140500*T + 478911667279500) + 167419623735000) +
    2616431604750) + 212160651300) + T*(T*(-67232155126500*T - 190972730648700) + 13616642304720) +
    a*(D*(1010685173097600*D*T + T*(-1039438034762400*T - 165713037480900) + 7388747156700) +
    T*(T*(87683513544900*T + 236110869785700) - 27621091789200))))

def bP9 (a N T : Hull) : Hull :=
  N*a*(742427014329000*T - 167353713727200) + N*(N*T*(247475671443000*T - 167353713727200) -
    26661743608500*T + 3746316794220)

def bP10 (a N T : Hull) : Hull :=
  N*a*(180479495196000*T - 94615008087600) + N*(N*T*(94615008087600 - 180479495196000*T) +
    90239747598000*T)

def bP11 (a N T : Hull) : Hull :=
  N*a*(14617347544800*T + 25674824054880) + N*(N*T*(25674824054880 - 115447214282400*T) +
    7905300202800*T + 272459403216)

lemma band_P3 (a n t d : Hull) :
    (bP3 a n t d).band=Narrow.bP3 a.band n.band t.band d.band := by
  simp only [bP3,Narrow.bP3,band_mul,band_sub,band_add,band_pow]
  rfl

lemma band_P4 (a n t : Hull) :
    (bP4 a n t).band=Narrow.bP4 a.band n.band t.band := by
  simp only [bP4,Narrow.bP4,band_mul,band_sub,band_add]
  rfl

lemma band_P5 (a n t : Hull) :
    (bP5 a n t).band=Narrow.bP5 a.band n.band t.band := by
  simp only [bP5,Narrow.bP5,band_mul,band_sub,band_add]
  rfl

lemma band_P6 (a n t d : Hull) :
    (bP6 a n t d).band=Narrow.bP6 a.band n.band t.band d.band := by
  simp only [bP6,Narrow.bP6,band_mul,band_sub,band_add]
  rfl

lemma band_P7 (a n t d : Hull) :
    (bP7 a n t d).band=Narrow.bP7 a.band n.band t.band d.band := by
  simp only [bP7,Narrow.bP7,band_mul,band_sub,band_add]
  rfl

lemma band_P8 (a n t d : Hull) :
    (bP8 a n t d).band=Narrow.bP8 a.band n.band t.band d.band := by
  simp only [bP8,Narrow.bP8,band_mul,band_sub,band_add,band_pow]
  rfl

lemma band_P9 (a n t : Hull) :
    (bP9 a n t).band=Narrow.bP9 a.band n.band t.band := by
  simp only [bP9,Narrow.bP9,band_mul,band_sub,band_add]
  rfl

lemma band_P10 (a n t : Hull) :
    (bP10 a n t).band=Narrow.bP10 a.band n.band t.band := by
  simp only [bP10,Narrow.bP10,band_mul,band_sub,band_add]
  rfl

lemma band_P11 (a n t : Hull) :
    (bP11 a n t).band=Narrow.bP11 a.band n.band t.band := by
  simp only [bP11,Narrow.bP11,band_mul,band_sub,band_add]
  rfl

end Hull

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
