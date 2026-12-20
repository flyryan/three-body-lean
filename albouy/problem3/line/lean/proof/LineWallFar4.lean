import LineWallOperator

/-! Exact polynomial check at a binary wall. Reproduce with Generate.py. -/
namespace Three.LineWall
noncomputable section
open Filter Topology ZPlane LogPole LineValue
variable {K E : Type*} [Field K] [Field E] {P : Point K E}
variable {H : E → E} {x v z r u : E} {a b c d e f : K} {n : ℕ}

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

namespace Far4

def form {R : Type*} [CommRing R] (z x v : R) :=
  -4101*v^4 + 24606*v^3*x + 89260*v^3*z - 53784*v^3 - 45279*v^2*x^2 - 361332*v^2*x*z +
  188244*v^2*x - 324324*v^2*z^2 + 1275264*v^2*z - 186624*v^2 + 25704*v*x^3 + 303696*v*x^2*z -
  191808*v*x^2 - 2457216*v*x*z + 186624*v*x + 14556672*v*z^2 - 186624*v*z - 1119744*v +
  57348*x^3 + 1158624*x^2*z - 69984*x^2 - 8071488*x*z^2 + 186624*x*z - 1679616*x + 279936*z^3 +
  839808*z^2

def lower {R : Type*} [CommRing R] (z x v : R) :=
  41010*v^4 - 188982*v^3*x - 629112*v^3*z + 403380*v^3 + 258228*v^2*x^2 + 1691388*v^2*x*z -
  1136592*v^2*x + 648648*v^2*z^2 - 6283008*v^2*z + 933120*v^2 - 102816*v*x^3 - 911088*v*x^2*z +
  939276*v*x^2 + 9688896*v*x*z - 886464*v*x - 37184832*v*z^2 + 746496*v*z + 2799360*v -
  229392*x^3 + 34992*x^2*z^2 - 3475872*x^2*z + 139968*x^2 + 3709152*x*z^3 + 22721472*x*z^2 -
  839808*x*z - 1679616*x - 279936*z^3 - 1679616*z^2

def part {R : Type*} [CommRing R] (z x v : R) :=
  -16404*v^3 + 73818*v^2*x + 267780*v^2*z - 161352*v^2 - 90558*v*x^2 - 722664*v*x*z + 376488*v*x
  - 648648*v*z^2 + 2550528*v*z - 373248*v + 25704*x^3 + 303696*x^2*z - 191808*x^2 - 2457216*x*z
  + 186624*x + 14556672*z^2 - 186624*z - 1119744

def sq {R : Type*} [CommRing R] (z : R) :=
  139968 - 34992*z^2

def lin {R : Type*} [CommRing R] (z : R) :=
  -3709152*z^3 - 6578496*z^2 + 279936*z + 8398080

def rest {R : Type*} [CommRing R] (z d e f : R) :=
  -34992*d*z + 69984*d - 34992*e*z^2 + 69984*e*z - 34992*e - 34992*f*z^3 + 69984*f*z^2 +
  104976*f*z - 279936*f - 314928*z^5 + 209952*z^4 - 9272880*z^3 - 6788448*z^2 + 32157648*z -
  10847520

def err {R : Type*} [CommRing R] (z r u : R) :=
  -102816*r^5*z^4 + 411264*r^5*z^3 - 616896*r^5*z^2 + 411264*r^5*z - 102816*r^5 +
  310824*r^4*u*z^4 - 1243296*r^4*u*z^3 + 1864944*r^4*u*z^2 - 1243296*r^4*u*z + 310824*r^4*u +
  154224*r^4*z^6 - 591192*r^4*z^5 - 392256*r^4*z^4 + 4936248*r^4*z^3 - 8111232*r^4*z^2 +
  5321808*r^4*z - 1317600*r^4 - 322164*r^3*u^2*z^4 + 1288656*r^3*u^2*z^3 - 1932984*r^3*u^2*z^2 +
  1288656*r^3*u^2*z - 322164*r^3*u^2 - 466236*r^3*u*z^6 + 1748682*r^3*u*z^5 + 558288*r^3*u*z^4 -
  12425490*r^3*u*z^3 + 20730168*r^3*u*z^2 - 13449708*r^3*u*z + 3304296*r^3*u - 231336*r^3*z^8 +
  1079568*r^3*z^7 - 208440*r^3*z^6 - 4177440*r^3*z^5 + 6051672*r^3*z^4 + 3802032*r^3*z^3 -
  12665376*r^3*z^2 + 7954848*r^3*z - 1836864*r^3 + 130560*r^2*u^3*z^4 - 522240*r^2*u^3*z^3 +
  783360*r^2*u^3*z^2 - 522240*r^2*u^3*z + 130560*r^2*u^3 + 171234*r^2*u^2*z^6 -
  520560*r^2*u^2*z^5 - 1654428*r^2*u^2*z^4 + 10401600*r^2*u^2*z^3 - 16228746*r^2*u^2*z^2 +
  10331616*r^2*u^2*z - 2500716*r^2*u^2 + 815022*r^2*u*z^8 - 3803436*r^2*u*z^7 +
  3729186*r^2*u*z^6 + 410796*r^2*u*z^5 + 8691822*r^2*u*z^4 - 45312696*r^2*u*z^3 +
  63093024*r^2*u*z^2 - 35124624*r^2*u*z + 8315928*r^2*u - 2733264*r^2*z^8 + 14481504*r^2*z^7 -
  32047920*r^2*z^6 + 47178720*r^2*z^5 - 60756048*r^2*z^4 + 54751680*r^2*z^3 - 50559552*r^2*z^2 +
  29818368*r^2*z - 1140480*r^2 - 16404*r*u^4*z^4 + 65616*r*u^4*z^3 - 98424*r*u^4*z^2 +
  65616*r*u^4*z - 16404*r*u^4 + 123030*r*u^3*z^6 - 582342*r*u^3*z^5 + 1447524*r*u^3*z^4 -
  3140850*r*u^3*z^3 + 4018206*r*u^3*z^2 - 2427276*r*u^3*z + 561708*r*u^3 - 664362*r*u^2*z^8 +
  3100356*r*u^2*z^7 - 6392934*r*u^2*z^6 + 14765016*r*u^2*z^5 - 34507794*r*u^2*z^4 +
  58460724*r*u^2*z^3 - 58247376*r*u^2*z^2 + 29894544*r*u^2*z - 7072536*r*u^2 + 6503976*r*u*z^8 -
  33740280*r*u*z^7 + 69011064*r*u*z^6 - 118182384*r*u*z^5 + 237908952*r*u*z^4 -
  350106048*r*u*z^3 + 304553952*r*u*z^2 - 133929072*r*u*z + 21095424*r*u + 22114944*r*z^7 -
  104882688*r*z^6 + 289298304*r*z^5 - 729077760*r*z^4 + 1300178304*r*z^3 - 1071657216*r*z^2 +
  286467840*r*z + 27993600*r - 49212*u^4*z^6 + 213252*u^4*z^5 - 360888*u^4*z^4 + 377292*u^4*z^3
  - 311676*u^4*z^2 + 164040*u^4*z - 32808*u^4 + 147636*u^3*z^8 - 688968*u^3*z^7 +
  2099256*u^3*z^6 - 6491412*u^3*z^5 + 13188804*u^3*z^4 - 15816348*u^3*z^3 + 11248212*u^3*z^2 -
  4594656*u^3*z + 1055112*u^3 - 2410020*u^2*z^8 + 12698928*u^2*z^7 - 29877348*u^2*z^6 +
  70068936*u^2*z^5 - 158281332*u^2*z^4 + 224217312*u^2*z^3 - 171620136*u^2*z^2 + 63484272*u^2*z
  - 9238464*u^2 + 5837832*u*z^8 - 50197968*u*z^7 + 161724600*u*z^6 - 273389904*u*z^5 +
  438092712*u*z^4 - 800953920*u*z^3 + 935320608*u*z^2 - 475113600*u*z + 44921952*u -
  131010048*z^7 + 613059840*z^6 - 1147737600*z^5 + 2209441536*z^4 - 4554745344*z^3 +
  5590695168*z^2 - 3041597952*z + 342641664

theorem err_mem {z r u : E}
    (hz : z ∈ P.S) (hr : r ∈ P.S) (hu : u ∈ P.S) :
    err z r u ∈ P.S := by
  let z' : P.S := ⟨z,hz⟩
  let r' : P.S := ⟨r,hr⟩
  let u' : P.S := ⟨u,hu⟩
  have w : P.S.subtype (err z' r' u') = err z r u := by
    simp only [err,map_add,map_mul,map_sub,map_neg,map_pow,map_ofNat]
    rfl
  rw [←w]
  exact (err z' r' u').property

theorem rest_mem {z d e f : E}
    (hz : z ∈ P.S) (hd : d ∈ P.S) (he : e ∈ P.S) (hf : f ∈ P.S) :
    rest z d e f ∈ P.S := by
  let z' : P.S := ⟨z,hz⟩
  let d' : P.S := ⟨d,hd⟩
  let e' : P.S := ⟨e,he⟩
  let f' : P.S := ⟨f,hf⟩
  have w : P.S.subtype (rest z' d' e' f') = rest z d e f := by
    simp only [rest,map_add,map_mul,map_sub,map_neg,map_pow,map_ofNat]
    rfl
  rw [←w]
  exact (rest z' d' e' f').property

theorem differential (g : Law H) (hz : H z=z) (hx : H x=v) :
    H (form z x v) - ((4:ℕ):E)*form z x v - (sq z*x^2+lin z*x) =
      lower z x v + part z x v * H v := by
  simp only [form,g.add,g.sub,g.neg,prodD g,power g,digit g,hz,hx]
  norm_num [sq,lin,lower,part]
  ring

theorem identity (z r u : E) :
    den (1-z) (4+z*r)*lower z (z*r) (z*u) +
      num (1-z) (farP z) (farQ z) (4+z*r) (z*u)*part z (z*r) (z*u) =
      z^(4+1)*err z r u := by
  unfold lower part farP farQ num den err
  ring

variable [CharZero K] [CharZero E] {F : Fin (n+1) → E}

theorem pull (t : Far P H z F d e f) :
    Silent P H ((sq z * (z^2*(P.i d+P.i e*z+P.i f*z^2) + (farMean z-4)^2) +
      lin z*(farMean z-4))/z^4) := by
  apply t.pull
  intro i
  have l := t.site
  refine l.oper (J:=form) (A:=lower) (B:=part) (R:=err)
    (t.orbit i) (t.close i) (t.rate i) (by simpa using P.one.sub l.vanish)
    (a:=4) (by simpa using P.nat 4) (by norm_num)
    (differential l.law l.hz ?_) (identity z) (fun _ _ j g => err_mem l.vanish.reg j g)
  rw [l.law.sub,digit l.law,sub_zero]

theorem relation (t : Far P H z F d e f) : f=d/4+30 := by
  have l := t.site
  have i : Value P (1-z) 1 := by simpa using P.one.sub l.vanish
  have j : Value P ((1-z)^2) 1 := by simpa using i.pow 2
  have hz := i.ne one_ne_zero
  have h := l.read4 (pull t) j (-33592320) (139968*d - 7278336) (139968*e + 27153792) (-34992*d + 139968*f - 4199040)
    (rest_mem l.vanish.reg (P.const d).reg (P.const e).reg (P.const f).reg) (by
      simp only [map_mul,map_sub,map_ofNat,map_neg,map_add,sq,lin,rest,farMean]
      field_simp
      ring)
  linear_combination (1/139968) * h

end Far4

end
end Three.LineWall
