import LineWallConstant

/-! Exact polynomial check at a binary wall. Reproduce with Generate.py. -/
namespace Three.LineWall
noncomputable section
open Filter Topology ZPlane LogPole LineValue
variable {K E : Type*} [Field K] [Field E] {P : Point K E}
variable {H : E → E} {x v z r u : E} {a b c d e f : K} {n : ℕ}

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

namespace NearTest

def form {R : Type*} [CommRing R] (b c z x v : R) :=
  24*b^2*v + 12*b^2*x - 24*b*c^2*z^2 + 48*b*c*v + 12*b*c*x*z + 24*b*c*x - 3*b*x^2 - 24*c^3*z^2 +
  24*c^2*v + 12*c^2*x*z + 12*c^2*x - 3*c*x^2*z - 3*c*x^2 + x^3

def lower {R : Type*} [CommRing R] (a b c z x v : R) :=
  -240*a*b^2*z^3 - 480*a*b*c*z^3 - 240*a*c^2*z^3 - 96*b^3*z^3 - 288*b^2*c*z^3 - 60*b^2*v +
  36*b^2*x - 288*b*c^2*z^3 + 24*b*c^2*z^2 + 12*b*c*v*z - 120*b*c*v - 24*b*c*x*z + 72*b*c*x -
  6*b*v*x + 6*b*x^2 - 96*c^3*z^3 + 24*c^3*z^2 + 12*c^2*v*z - 60*c^2*v - 12*c^2*x*z^2 -
  24*c^2*x*z + 36*c^2*x - 6*c*v*x*z - 6*c*v*x + 12*c*x^2*z + 6*c*x^2 + 3*v*x^2 - 3*x^3

def part {R : Type*} [CommRing R] (b c : R) :=
  24*b^2 + 48*b*c + 24*c^2

def sq {R : Type*} [CommRing R] (b c z : R) :=
  3*b - 6*c*z + 3*c

def lin {R : Type*} [CommRing R] (b c z : R) :=
  -72*b^2 - 144*b*c + 12*c^2*z^2 - 72*c^2

def con {R : Type*} [CommRing R] (a b c : R) :=
  240*a*b^2 + 480*a*b*c + 240*a*c^2 + 96*b^3 + 288*b^2*c + 288*b*c^2 + 96*c^3

def rest {R : Type*} [CommRing R] (a b c z d e f : R) :=
  12*a^2*b*z^4 + 72*a^2*b*z^3 + 180*a^2*b*z^2 + 264*a^2*b*z + 204*a^2*b - 24*a^2*c*z^5 -
  132*a^2*c*z^4 - 288*a^2*c*z^3 - 348*a^2*c*z^2 - 240*a^2*c*z - 84*a^2*c + 24*a*b^2*z^4 +
  96*a*b^2*z^3 + 144*a*b^2*z^2 + 216*a*b^2*z + 96*a*b^2 - 48*a*b*c*z^5 - 168*a*b*c*z^4 -
  144*a*b*c*z^3 + 120*a*b*c*z^2 + 624*a*b*c*z + 504*a*b*c - 96*a*c^2*z^4 - 360*a*c^2*z^3 -
  504*a*c^2*z^2 - 264*a*c^2*z - 48*a*c^2 + 12*b^3*z^4 + 24*b^3*z^3 + 12*b^3*z^2 - 48*b^3*z -
  96*b^3 - 24*b^2*c*z^5 - 36*b^2*c*z^4 + 48*b^2*c*z^3 + 132*b^2*c*z^2 + 120*b^2*c*z - 96*b^2*c -
  96*b*c^2*z^4 - 168*b*c^2*z^3 - 24*b*c^2*z^2 + 336*b*c^2*z + 204*b*c^2 + 3*b*e*z + 6*b*e +
  3*b*f*z^2 + 6*b*f*z + 3*b*f - 96*c^3*z^3 - 192*c^3*z^2 - 48*c^3*z + 36*c^3 - 6*c*d*z - 12*c*d
  - 6*c*e*z^2 - 9*c*e*z - 6*c*f*z^3 - 9*c*f*z^2 + 3*c*f

def err {R : Type*} [CommRing R] (a b c z r u : R) :=
  -96*a^2*b^2*z^6 - 576*a^2*b^2*z^5 - 1440*a^2*b^2*z^4 - 1728*a^2*b^2*z^3 - 864*a^2*b^2*z^2 -
  192*a^2*b*c*z^6 - 1152*a^2*b*c*z^5 - 2880*a^2*b*c*z^4 - 3456*a^2*b*c*z^3 - 1728*a^2*b*c*z^2 -
  96*a^2*c^2*z^6 - 576*a^2*c^2*z^5 - 1440*a^2*c^2*z^4 - 1728*a^2*c^2*z^3 - 864*a^2*c^2*z^2 -
  192*a*b^3*z^6 - 960*a*b^3*z^5 - 1920*a*b^3*z^4 - 2304*a*b^3*z^3 - 2784*a*b^3*z^2 -
  3072*a*b^3*z - 1440*a*b^3 - 384*a*b^2*c*z^6 - 1920*a*b^2*c*z^5 - 3840*a*b^2*c*z^4 -
  4800*a*b^2*c*z^3 - 6432*a*b^2*c*z^2 - 7488*a*b^2*c*z - 3744*a*b^2*c - 384*a*b^2*r*z^4 -
  1584*a*b^2*r*z^3 - 2496*a*b^2*r*z^2 - 1584*a*b^2*r*z - 288*a*b^2*r + 48*a*b^2*u*z^4 +
  240*a*b^2*u*z^3 + 480*a*b^2*u*z^2 + 432*a*b^2*u*z + 144*a*b^2*u - 192*a*b*c^2*z^6 -
  960*a*b*c^2*z^5 - 1920*a*b*c^2*z^4 - 2688*a*b*c^2*z^3 - 4512*a*b*c^2*z^2 - 5760*a*b*c^2*z -
  3168*a*b*c^2 - 768*a*b*c*r*z^4 - 3168*a*b*c*r*z^3 - 4992*a*b*c*r*z^2 - 3168*a*b*c*r*z -
  576*a*b*c*r + 96*a*b*c*u*z^4 + 480*a*b*c*u*z^3 + 960*a*b*c*u*z^2 + 864*a*b*c*u*z + 288*a*b*c*u
  - 192*a*c^3*z^3 - 864*a*c^3*z^2 - 1344*a*c^3*z - 864*a*c^3 - 384*a*c^2*r*z^4 -
  1584*a*c^2*r*z^3 - 2496*a*c^2*r*z^2 - 1584*a*c^2*r*z - 288*a*c^2*r + 48*a*c^2*u*z^4 +
  240*a*c^2*u*z^3 + 480*a*c^2*u*z^2 + 432*a*c^2*u*z + 144*a*c^2*u - 96*b^4*z^6 - 384*b^4*z^5 -
  576*b^4*z^4 - 384*b^4*z^3 - 96*b^4*z^2 - 192*b^3*c*z^6 - 768*b^3*c*z^5 - 1152*b^3*c*z^4 -
  768*b^3*c*z^3 - 768*b^3*c*z^2 - 1536*b^3*c*z - 960*b^3*c - 96*b^3*r*z^4 - 384*b^3*r*z^3 -
  576*b^3*r*z^2 - 384*b^3*r*z - 96*b^3*r + 48*b^3*u*z^4 + 192*b^3*u*z^3 + 288*b^3*u*z^2 +
  192*b^3*u*z + 48*b^3*u - 96*b^2*c^2*z^6 - 384*b^2*c^2*z^5 - 576*b^2*c^2*z^4 - 768*b^2*c^2*z^3
  - 2688*b^2*c^2*z^2 - 4992*b^2*c^2*z - 2880*b^2*c^2 - 384*b^2*c*r*z^4 - 1536*b^2*c*r*z^3 -
  2400*b^2*c*r*z^2 - 1536*b^2*c*r*z - 288*b^2*c*r + 96*b^2*c*u*z^4 + 384*b^2*c*u*z^3 +
  624*b^2*c*u*z^2 + 480*b^2*c*u*z + 144*b^2*c*u - 768*b*c^3*z^3 - 3456*b*c^3*z^2 - 5376*b*c^3*z
  - 2880*b*c^3 - 480*b*c^2*r*z^4 - 1920*b*c^2*r*z^3 - 3072*b*c^2*r*z^2 - 1920*b*c^2*r*z -
  288*b*c^2*r + 48*b*c^2*u*z^4 + 192*b*c^2*u*z^3 + 384*b*c^2*u*z^2 + 384*b*c^2*u*z + 144*b*c^2*u
  - 384*c^4*z^3 - 1440*c^4*z^2 - 1920*c^4*z - 960*c^4 - 192*c^3*r*z^4 - 768*c^3*r*z^3 -
  1248*c^3*r*z^2 - 768*c^3*r*z - 96*c^3*r + 48*c^3*u*z^2 + 96*c^3*u*z + 48*c^3*u -
  24*c^2*r^2*z^4 - 96*c^2*r^2*z^3 - 144*c^2*r^2*z^2 - 96*c^2*r^2*z - 24*c^2*r^2 + 24*c*r^3*z^4 +
  96*c*r^3*z^3 + 144*c*r^3*z^2 + 96*c*r^3*z + 24*c*r^3 - 12*c*r^2*u*z^4 - 48*c*r^2*u*z^3 -
  72*c*r^2*u*z^2 - 48*c*r^2*u*z - 12*c*r^2*u - 6*r^4*z^4 - 24*r^4*z^3 - 36*r^4*z^2 - 24*r^4*z -
  6*r^4 + 6*r^3*u*z^4 + 24*r^3*u*z^3 + 36*r^3*u*z^2 + 24*r^3*u*z + 6*r^3*u

theorem err_mem {a b c z r u : E}
    (ha : a ∈ P.S) (hb : b ∈ P.S) (hc : c ∈ P.S) (hz : z ∈ P.S) (hr : r ∈ P.S) (hu : u ∈ P.S) :
    err a b c z r u ∈ P.S := by
  let a' : P.S := ⟨a,ha⟩
  let b' : P.S := ⟨b,hb⟩
  let c' : P.S := ⟨c,hc⟩
  let z' : P.S := ⟨z,hz⟩
  let r' : P.S := ⟨r,hr⟩
  let u' : P.S := ⟨u,hu⟩
  have w : P.S.subtype (err a' b' c' z' r' u') = err a b c z r u := by
    simp only [err,map_add,map_mul,map_sub,map_neg,map_pow,map_ofNat]
    rfl
  rw [←w]
  exact (err a' b' c' z' r' u').property

theorem rest_mem {a b c z d e f : E}
    (ha : a ∈ P.S) (hb : b ∈ P.S) (hc : c ∈ P.S) (hz : z ∈ P.S) (hd : d ∈ P.S) (he : e ∈ P.S) (hf : f ∈ P.S) :
    rest a b c z d e f ∈ P.S := by
  let a' : P.S := ⟨a,ha⟩
  let b' : P.S := ⟨b,hb⟩
  let c' : P.S := ⟨c,hc⟩
  let z' : P.S := ⟨z,hz⟩
  let d' : P.S := ⟨d,hd⟩
  let e' : P.S := ⟨e,he⟩
  let f' : P.S := ⟨f,hf⟩
  have w : P.S.subtype (rest a' b' c' z' d' e' f') = rest a b c z d e f := by
    simp only [rest,map_add,map_mul,map_sub,map_pow,map_ofNat]
    rfl
  rw [←w]
  exact (rest a' b' c' z' d' e' f').property

theorem differential {a b c : E} (g : Law H) (hz : H z=z)
    (hb : H b=0) (hc : H c=0) (hx : H x=v) :
    H (form b c z x v) - ((3:ℕ):E)*form b c z x v -
      (sq b c z*x^2+lin b c z*x+con a b c*z^3) =
      lower a b c z x v + part b c * H v := by
  simp only [form,g.add,g.sub,prodD g,power g,digit g,hz,hx,hb,hc]
  norm_num [sq,lin,con,lower,part]
  ring

theorem identity (a b c z r u : E) :
    den (1+z) (2*(b+c)+z*r)*lower a b c z (z*r) (z*u) +
      num (1+z) (sideNumerator a b c z) (sidePotential a b c z)
        (2*(b+c)+z*r) (z*u)*part b c = z^(3+1)*err a b c z r u := by
  unfold lower part sideNumerator sidePotential num den err
  ring

variable [CharZero K] [CharZero E] {F : Fin (n+1) → E}

theorem pull (t : Near P H z F a b c d e f) (h : (b+c) ≠ 0) :
    Silent P H ((sq (P.i b) (P.i c) z *
      (z^2*(P.i d+P.i e*z+P.i f*z^2) + (sideExpected (P.i a) (P.i b) (P.i c) z-2*(P.i b+P.i c))^2) +
      lin (P.i b) (P.i c) z*(sideExpected (P.i a) (P.i b) (P.i c) z-2*(P.i b+P.i c)) +
      con (P.i a) (P.i b) (P.i c)*z^3)/z^3) := by
  apply t.extra
  intro i
  have l := t.site
  have g : Value P (2*(P.i b+P.i c)) (2*(b+c)) := by
    simpa only [map_mul,map_add,map_ofNat] using P.const (2*(b+c))
  refine l.oper (J:=form (P.i b) (P.i c)) (A:=lower (P.i a) (P.i b) (P.i c))
    (B:=fun _ _ _ => part (P.i b) (P.i c)) (R:=err (P.i a) (P.i b) (P.i c))
    (t.orbit i) (t.close i) (t.rate i) (by simpa using P.one.add l.vanish)
    g (mul_ne_zero two_ne_zero h)
    (differential l.law l.hz (l.constant b) (l.constant c) ?_)
    (identity (P.i a) (P.i b) (P.i c) z)
    (fun _ _ j g => err_mem (P.const a).reg (P.const b).reg (P.const c).reg l.vanish.reg j g)
  rw [l.law.sub,prodD l.law,l.law.add,(l.constant b),(l.constant c),digit l.law]
  ring

theorem relation (t : Near P H z F a b c d e f) (h : (b+c) ≠ 0)
    (balance : b*(a+c)=a*c) : (b+c)*e-2*c*d=16*(b+c)^2*(a+b+c) := by
  have l := t.site
  have i : Value P (1+z) 1 := by simpa using P.one.add l.vanish
  have j : Value P ((1+z)^2) 1 := by simpa using i.pow 2
  have hz := i.ne one_ne_zero
  have q := l.read3 (pull t h) j
    (-288*a*b^2 - 576*a*b*c - 288*a*c^2 - 288*b^2*c - 576*b*c^2 - 288*c^3)
    (48*a^2*b + 48*a^2*c - 144*a*b^2 - 192*a*b*c - 48*a*c^2 - 144*b^2*c - 240*b*c^2 + 3*b*d - 96*c^3 + 3*c*d)
    (48*a^2*b - 48*a^2*c - 48*a*b^2 - 96*a*c^2 - 48*b^3 - 144*b^2*c - 96*b*c^2 + 3*b*e - 48*c^3 - 6*c*d + 3*c*e)
    (rest_mem (P.const a).reg (P.const b).reg (P.const c).reg l.vanish.reg
      (P.const d).reg (P.const e).reg (P.const f).reg) (by
      simp only [map_mul,map_sub,map_ofNat,map_neg,map_add,map_pow,sq,lin,rest,con,sideExpected]
      field_simp
      ring)
  linear_combination (1/3)*q - (16*(a + c)) * balance

end NearTest

end
end Three.LineWall
