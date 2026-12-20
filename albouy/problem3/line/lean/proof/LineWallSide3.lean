import LineWallOperator

/-! Exact polynomial check at a binary wall. Reproduce with Generate.py. -/
namespace Three.LineWall
noncomputable section
open Filter Topology ZPlane LogPole LineValue
variable {K E : Type*} [Field K] [Field E] {P : Point K E}
variable {H : E → E} {x v z r u : E} {a b c d e f : K} {n : ℕ}

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

namespace Side3

def form {R : Type*} [CommRing R] (z x v : R) :=
  -992*v^3 + 4464*v^2*x - 6408*v^2*z - 17496*v^2 - 3780*v*x^2 + 7560*v*x*z + 34992*v*x +
  69984*v*z + 2916*v - 17739*x^2 - 34020*x*z + 1458*x - 1944*z^2

def lower {R : Type*} [CommRing R] (z x v : R) :=
  7440*v^3 - 20952*v^2*x + 20376*v^2*z + 87480*v^2 + 11340*v*x^2 - 15120*v*x*z - 140454*v*x -
  173988*v*z - 7290*v + 324*x^2*z + 52974*x^2 - 23976*x*z^2 + 103032*x*z + 4374*x + 1944*z^2

def part {R : Type*} [CommRing R] (z x v : R) :=
  -2976*v^2 + 8928*v*x - 12816*v*z - 34992*v - 3780*x^2 + 7560*x*z + 34992*x + 69984*z + 2916

def sq {R : Type*} [CommRing R] (z : R) :=
  243 - 324*z

def lin {R : Type*} [CommRing R] (z : R) :=
  23976*z^2 - 34992*z - 8748

def rest {R : Type*} [CommRing R] (z d e f : R) :=
  -324*d*z - 648*d - 324*e*z^2 - 405*e*z + 162*e - 324*f*z^3 - 405*f*z^2 + 162*f*z + 243*f -
  2916*z^5 - 19197*z^4 + 25434*z^3 + 176499*z^2 + 7452*z - 132840

def err {R : Type*} [CommRing R] (z r u : R) :=
  15120*r^4*z^4 + 60480*r^4*z^3 + 90720*r^4*z^2 + 60480*r^4*z + 15120*r^4 - 35712*r^3*u*z^4 -
  142848*r^3*u*z^3 - 214272*r^3*u*z^2 - 142848*r^3*u*z - 35712*r^3*u - 22680*r^3*z^6 -
  83160*r^3*z^5 - 135432*r^3*z^4 - 262008*r^3*z^3 - 321192*r^3*z^2 - 178848*r^3*z - 44712*r^3 +
  23568*r^2*u^2*z^4 + 94272*r^2*u^2*z^3 + 141408*r^2*u^2*z^2 + 94272*r^2*u^2*z + 23568*r^2*u^2 +
  42228*r^2*u*z^6 + 143496*r^2*u*z^5 + 218088*r^2*u*z^4 + 536760*r^2*u*z^3 + 748908*r^2*u*z^2 +
  438624*r^2*u*z + 109656*r^2*u + 34020*r^2*z^8 + 181440*r^2*z^7 + 446040*r^2*z^6 +
  572832*r^2*z^5 + 264492*r^2*z^4 - 304560*r^2*z^3 - 115128*r^2*z^2 + 116640*r^2*z - 2592*r^2 -
  2976*r*u^3*z^4 - 11904*r*u^3*z^3 - 17856*r*u^3*z^2 - 11904*r*u^3*z - 2976*r*u^3 +
  8928*r*u^2*z^6 + 59520*r*u^2*z^5 + 112656*r*u^2*z^4 - 96960*r*u^2*z^3 - 356736*r*u^2*z^2 -
  263616*r*u^2*z - 65904*r*u^2 - 80352*r*u*z^8 - 428544*r*u*z^7 - 1000584*r*u*z^6 -
  745344*r*u*z^5 + 1138032*r*u*z^4 + 2717424*r*u*z^3 + 1719432*r*u*z^2 + 273744*r*u*z -
  102096*r*u - 68040*r*z^8 - 677808*r*z^7 - 2480976*r*z^6 - 3682368*r*z^5 + 1075680*r*z^4 +
  10557000*r*z^3 + 15415920*r*z^2 + 10676664*r*z + 3369816*r - 8928*u^3*z^6 - 41664*u^3*z^5 -
  77376*u^3*z^4 - 53568*u^3*z^3 + 8928*u^3*z^2 + 23808*u^3*z + 5952*u^3 + 26784*u^2*z^8 +
  142848*u^2*z^7 + 277008*u^2*z^6 - 129648*u^2*z^5 - 1349856*u^2*z^4 - 2186592*u^2*z^3 -
  1567728*u^2*z^2 - 450480*u^2*z + 37536*u^2 + 115344*u*z^8 + 930096*u*z^7 + 3038112*u*z^6 +
  4585536*u*z^5 + 539676*u*z^4 - 8536824*u*z^3 - 13134960*u*z^2 - 9347544*u*z - 3281724*u -
  629856*z^7 - 3385476*z^6 - 7558272*z^5 - 3948264*z^4 + 12235536*z^3 + 23482548*z^2 +
  17379360*z + 6351048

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
    H (form z x v) - ((3:ℕ):E)*form z x v - (sq z*x^2+lin z*x) =
      lower z x v + part z x v * H v := by
  simp only [form,g.add,g.sub,g.neg,prodD g,power g,digit g,hz,hx]
  norm_num [sq,lin,lower,part]
  ring

theorem identity (z r u : E) :
    den (1+z) (3+z*r)*lower z (z*r) (z*u) +
      num (1+z) (sideP z) (sideQ z) (3+z*r) (z*u)*part z (z*r) (z*u) =
      z^(3+1)*err z r u := by
  unfold lower part sideP sideQ num den err
  ring

variable [CharZero K] [CharZero E] {F : Fin (n+1) → E}

theorem pull (t : Side P H z F d e f) :
    Silent P H ((sq z * (z^2*(P.i d+P.i e*z+P.i f*z^2) + (sideMean z-3)^2) +
      lin z*(sideMean z-3))/z^3) := by
  apply t.pull
  intro i
  have l := t.site
  refine l.oper (J:=form) (A:=lower) (B:=part) (R:=err)
    (t.orbit i) (t.close i) (t.rate i) (by simpa using P.one.add l.vanish)
    (a:=3) (by simpa using P.nat 3) (by norm_num)
    (differential l.law l.hz ?_) (identity z) (fun _ _ j g => err_mem l.vanish.reg j g)
  rw [l.law.sub,digit l.law,sub_zero]

theorem relation (t : Side P H z F d e f) : e=4*d/3+60 := by
  have l := t.site
  have i : Value P (1+z) 1 := by simpa using P.one.add l.vanish
  have j : Value P ((1+z)^2) 1 := by simpa using i.pow 2
  have hz := i.ne one_ne_zero
  have h := l.read3 (pull t) j (-69984) (243*d - 299376) (-324*d + 243*e - 14580)
    (rest_mem l.vanish.reg (P.const d).reg (P.const e).reg (P.const f).reg) (by
      simp only [map_mul,map_sub,map_ofNat,map_neg,map_add,sq,lin,rest,sideMean]
      field_simp
      ring)
  linear_combination (1/243) * h

end Side3

end
end Three.LineWall
