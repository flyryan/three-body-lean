import LineWallOperator

/-! Exact polynomial check at a binary wall. Reproduce with Generate.py. -/
namespace Three.LineWall
noncomputable section
open Filter Topology ZPlane LogPole LineValue
variable {K E : Type*} [Field K] [Field E] {P : Point K E}
variable {H : E → E} {x v z r u : E} {a b c d e f : K} {n : ℕ}

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

namespace Side4

def form {R : Type*} [CommRing R] (z x v : R) :=
  61975*v^4 - 371850*v^3*x + 440356*v^3*z + 775494*v^3 + 642789*v^2*x^2 - 1206108*v^2*x*z -
  2714229*v^2*x + 29700*v^2*z^2 - 2192832*v^2*z - 31104*v^2 - 342360*v*x^3 + 885600*v*x^2*z +
  3107160*v*x^2 + 4364928*v*x*z + 31104*v*x + 5155488*v*z^2 + 31104*v*z - 139968*v - 1168425*x^3
  - 2166912*x^2*z - 11664*x^2 - 2608848*x*z^2 - 31104*x*z - 209952*x - 2260224*z^3 + 46656*z^2

def lower {R : Type*} [CommRing R] (z x v : R) :=
  -619750*v^4 + 2772978*v^3*x - 2527176*v^3*z - 5816205*v^3 - 3598236*v^2*x^2 + 5389524*v^2*x*z
  + 17071236*v^2*x - 59400*v^2*z^2 + 10943424*v^2*z + 155520*v^2 + 1369440*v*x^3 -
  2656800*v*x^2*z - 15933915*v*x^2 - 17428608*v*x*z - 147744*v*x - 12919824*v*z^2 - 124416*v*z +
  349920*v + 4673700*x^3 + 10368*x^2*z^2 + 6500736*x^2*z + 23328*x^2 - 1451520*x*z^3 +
  7764336*x*z^2 + 139968*x*z - 209952*x + 2260224*z^3 - 93312*z^2

def part {R : Type*} [CommRing R] (z x v : R) :=
  247900*v^3 - 1115550*v^2*x + 1321068*v^2*z + 2326482*v^2 + 1285578*v*x^2 - 2412216*v*x*z -
  5428458*v*x + 59400*v*z^2 - 4385664*v*z - 62208*v - 342360*x^3 + 885600*x^2*z + 3107160*x^2 +
  4364928*x*z + 31104*x + 5155488*z^2 + 31104*z - 139968

def sq {R : Type*} [CommRing R] (z : R) :=
  23328 - 10368*z^2

def lin {R : Type*} [CommRing R] (z : R) :=
  1451520*z^3 - 2546640*z^2 - 46656*z + 1049760

def rest {R : Type*} [CommRing R] (z d e f : R) :=
  -10368*d*z - 20736*d - 10368*e*z^2 - 20736*e*z - 10368*e - 10368*f*z^3 - 20736*f*z^2 +
  12960*f*z + 46656*f - 93312*z^5 - 684288*z^4 + 2563488*z^3 + 10986192*z^2 - 1223424*z -
  10040112

def err {R : Type*} [CommRing R] (z r u : R) :=
  1369440*r^5*z^4 + 5477760*r^5*z^3 + 8216640*r^5*z^2 + 5477760*r^5*z + 1369440*r^5 -
  4457592*r^4*u*z^4 - 17830368*r^4*u*z^3 - 26745552*r^4*u*z^2 - 17830368*r^4*u*z - 4457592*r^4*u
  - 2054160*r^4*z^6 - 7531920*r^4*z^5 - 13128480*r^4*z^4 - 27179280*r^4*z^3 - 34264080*r^4*z^2 -
  19647360*r^4*z - 4911840*r^4 + 4979196*r^3*u^2*z^4 + 19916784*r^3*u^2*z^3 +
  29875176*r^3*u^2*z^2 + 19916784*r^3*u^2*z + 4979196*r^3*u^2 + 6686388*r^3*u*z^6 +
  23489676*r^3*u*z^5 + 36743688*r^3*u*z^4 + 81284940*r^3*u*z^3 + 107772228*r^3*u*z^2 +
  61903584*r^3*u*z + 15475896*r^3*u + 3081240*r^3*z^8 + 16433280*r^3*z^7 + 41603760*r^3*z^6 +
  55928880*r^3*z^5 + 32577336*r^3*z^4 - 3986496*r^3*z^3 + 22022496*r^3*z^2 + 30363984*r^3*z +
  4932576*r^3 - 2138944*r^2*u^3*z^4 - 8555776*r^2*u^3*z^3 - 12833664*r^2*u^3*z^2 -
  8555776*r^2*u^3*z - 2138944*r^2*u^3 - 2836566*r^2*u^2*z^6 - 6544008*r^2*u^2*z^5 -
  6788892*r^2*u^2*z^4 - 55164576*r^2*u^2*z^3 - 100118754*r^2*u^2*z^2 - 64047504*r^2*u^2*z -
  16011876*r^2*u^2 - 11570202*r^2*u*z^8 - 61707744*r^2*u*z^7 - 148087764*r^2*u*z^6 -
  130769676*r^2*u*z^5 + 106867422*r^2*u*z^4 + 301713264*r^2*u*z^3 + 166438728*r^2*u*z^2 +
  8181612*r^2*u*z - 16799976*r^2*u - 7970400*r^2*z^8 - 70473240*r^2*z^7 - 243017280*r^2*z^6 -
  349220592*r^2*z^5 + 88490880*r^2*z^4 + 946703160*r^2*z^3 + 1355450112*r^2*z^2 +
  922676400*r^2*z + 292277376*r^2 + 247900*r*u^4*z^4 + 991600*r*u^4*z^3 + 1487400*r*u^4*z^2 +
  991600*r*u^4*z + 247900*r*u^4 - 1859250*r*u^3*z^6 - 10163900*r*u^3*z^5 - 19191044*r*u^3*z^4 +
  828524*r*u^3*z^3 + 29999186*r*u^3*z^2 + 24379024*r*u^3*z + 6094756*r*u^3 + 10039950*r*u^2*z^8
  + 53546400*r*u^2*z^7 + 118938060*r*u^2*z^6 + 50974590*r*u^2*z^5 - 247758270*r*u^2*z^4 -
  454330560*r*u^2*z^3 - 292133172*r*u^2*z^2 - 64144158*r*u^2*z + 14808504*r*u^2 +
  21709944*r*u*z^8 + 164642490*r*u*z^7 + 516617280*r*u*z^6 + 688939380*r*u*z^5 -
  178674768*r*u*z^4 - 1755471618*r*u*z^3 - 2413209456*r*u*z^2 - 1615243860*r*u*z - 511836480*r*u
  - 39284352*r*z^7 - 209796480*r*z^6 - 433242432*r*z^5 - 116665920*r*z^4 + 910984320*r*z^3 +
  1614147264*r*z^2 + 1200194496*r*z + 420308352*r + 743700*u^4*z^6 + 3470600*u^4*z^5 +
  6445400*u^4*z^4 + 4462200*u^4*z^3 - 743700*u^4*z^2 - 1983200*u^4*z - 495800*u^4 -
  2231100*u^3*z^8 - 11899200*u^3*z^7 - 22314196*u^3*z^6 + 12583598*u^3*z^5 + 110796816*u^3*z^4 +
  170231920*u^3*z^3 + 114533928*u^3*z^2 + 30201794*u^3*z - 3633736*u^3 - 11889612*u^2*z^8 -
  84349602*u^2*z^7 - 251526144*u^2*z^6 - 327628020*u^2*z^5 + 52810452*u^2*z^4 +
  731803242*u^2*z^3 + 993492432*u^2*z^2 + 664354212*u^2*z + 217379328*u^2 - 534600*u*z^8 +
  36619776*u*z^7 + 204775344*u*z^6 + 480244032*u*z^5 + 317432520*u*z^4 - 619486272*u*z^3 -
  1344147696*u*z^2 - 1061469792*u*z - 411743520*u - 46399392*z^7 - 247743360*z^6 - 546715008*z^5
  - 264663936*z^4 + 925740576*z^3 + 1717345152*z^2 + 1245497472*z + 452936448

theorem err_mem {z r u : E}
    (hz : z ∈ P.S) (hr : r ∈ P.S) (hu : u ∈ P.S) :
    err z r u ∈ P.S := by
  let z' : P.S := ⟨z,hz⟩
  let r' : P.S := ⟨r,hr⟩
  let u' : P.S := ⟨u,hu⟩
  have w : P.S.subtype (err z' r' u') = err z r u := by
    simp only [err,map_add,map_mul,map_sub,map_pow,map_ofNat]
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
  simp only [form,g.add,g.sub,prodD g,power g,digit g,hz,hx]
  norm_num [sq,lin,lower,part]
  ring

theorem identity (z r u : E) :
    den (1+z) (3+z*r)*lower z (z*r) (z*u) +
      num (1+z) (sideP z) (sideQ z) (3+z*r) (z*u)*part z (z*r) (z*u) =
      z^(4+1)*err z r u := by
  unfold lower part sideP sideQ num den err
  ring

variable [CharZero K] [CharZero E] {F : Fin (n+1) → E}

theorem pull (t : Side P H z F d e f) :
    Silent P H ((sq z * (z^2*(P.i d+P.i e*z+P.i f*z^2) + (sideMean z-3)^2) +
      lin z*(sideMean z-3))/z^4) := by
  apply t.pull
  intro i
  have l := t.site
  refine l.oper (J:=form) (A:=lower) (B:=part) (R:=err)
    (t.orbit i) (t.close i) (t.rate i) (by simpa using P.one.add l.vanish)
    (a:=3) (by simpa using P.nat 3) (by norm_num)
    (differential l.law l.hz ?_) (identity z) (fun _ _ j g => err_mem l.vanish.reg j g)
  rw [l.law.sub,digit l.law,sub_zero]

theorem relation (t : Side P H z F d e f) : f=4*d/9+100/3 := by
  have l := t.site
  have i : Value P (1+z) 1 := by simpa using P.one.add l.vanish
  have j : Value P ((1+z)^2) 1 := by simpa using i.pow 2
  have hz := i.ne one_ne_zero
  have h := l.read4 (pull t) j (8398080) (23328*d + 5318784) (23328*e - 11718432) (-10368*d + 23328*f - 777600)
    (rest_mem l.vanish.reg (P.const d).reg (P.const e).reg (P.const f).reg) (by
      simp only [map_mul,map_sub,map_ofNat,map_neg,map_add,sq,lin,rest,sideMean]
      field_simp
      ring)
  linear_combination (1/23328) * h

end Side4

end
end Three.LineWall
