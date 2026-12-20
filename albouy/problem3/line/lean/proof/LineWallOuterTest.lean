import LineWallConstant

/-! Exact polynomial check at a binary wall. Reproduce with Generate.py. -/
namespace Three.LineWall
noncomputable section
open Filter Topology ZPlane LogPole LineValue
variable {K E : Type*} [Field K] [Field E] {P : Point K E}
variable {H : E → E} {x v z r u : E} {a b c d e f : K} {n : ℕ}

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

namespace OuterTest

def form {R : Type*} [CommRing R] (a b c z x v : R) :=
  -48*a^2*b*z^2 + 24*a^2*v + 12*a^2*x - 96*a*b*c*z^2 + 24*a*b*x*z^2 - 24*a*c^2*z^2 + 48*a*c*v -
  12*a*c*x*z + 24*a*c*x - 3*a*x^2 - 48*b*c^2*z^2 + 24*b*c*x*z^2 - 24*c^3*z^2 + 24*c^2*v -
  12*c^2*x*z + 12*c^2*x + 3*c*x^2*z - 3*c*x^2 + x^3

def lower {R : Type*} [CommRing R] (a b c z x v : R) :=
  -96*a^3*z^3 + 48*a^2*b*z^3 + 48*a^2*b*z^2 - 96*a^2*c*z^3 - 60*a^2*v + 36*a^2*x + 96*a*b*c*z^2
  + 24*a*b*v*z^2 - 48*a*b*x*z^2 + 96*a*c^2*z^3 + 24*a*c^2*z^2 - 12*a*c*v*z - 120*a*c*v +
  24*a*c*x*z + 72*a*c*x - 6*a*v*x + 6*a*x^2 - 48*b*c^2*z^3 + 48*b*c^2*z^2 + 24*b*c*v*z^2 -
  48*b*c*x*z^2 + 96*c^3*z^3 + 24*c^3*z^2 - 12*c^2*v*z - 60*c^2*v - 12*c^2*x*z^2 + 24*c^2*x*z +
  36*c^2*x + 6*c*v*x*z - 6*c*v*x - 12*c*x^2*z + 6*c*x^2 + 3*v*x^2 - 3*x^3

def part {R : Type*} [CommRing R] (a c : R) :=
  24*a^2 + 48*a*c + 24*c^2

def sq {R : Type*} [CommRing R] (a c z : R) :=
  3*a + 6*c*z + 3*c

def lin {R : Type*} [CommRing R] (a b c z : R) :=
  -72*a^2 + 24*a*b*z^2 - 144*a*c + 24*b*c*z^2 + 12*c^2*z^2 - 72*c^2

def con {R : Type*} [CommRing R] (a b c : R) :=
  96*a^3 - 48*a^2*b + 96*a^2*c - 96*a*c^2 + 48*b*c^2 - 96*c^3

def rest {R : Type*} [CommRing R] (a b c z d e f : R) :=
  12*a^3*z^4 - 24*a^3*z^3 + 12*a^3*z^2 - 48*a^3*z + 96*a^3 + 24*a^2*b*z^4 - 48*a^2*b*z^3 +
  48*a^2*b*z^2 - 216*a^2*b*z + 240*a^2*b + 24*a^2*c*z^5 - 36*a^2*c*z^4 + 48*a^2*c*z^3 -
  108*a^2*c*z^2 - 72*a^2*c*z + 192*a^2*c + 12*a*b^2*z^4 - 24*a*b^2*z^3 - 12*a*b^2*z^2 +
  72*a*b^2*z - 36*a*b^2 + 48*a*b*c*z^5 - 168*a*b*c*z^4 + 288*a*b*c*z^3 - 216*a*b*c*z^2 -
  144*a*b*c*z + 168*a*b*c + 96*a*c^2*z^4 - 168*a*c^2*z^3 + 120*a*c^2*z^2 - 336*a*c^2*z +
  300*a*c^2 + 3*a*e*z - 6*a*e + 3*a*f*z^2 - 6*a*f*z + 3*a*f + 24*b^2*c*z^5 - 132*b^2*c*z^4 +
  336*b^2*c*z^3 - 444*b^2*c*z^2 + 288*b^2*c*z - 36*b^2*c + 96*b*c^2*z^4 - 360*b*c^2*z^3 +
  600*b*c^2*z^2 - 504*b*c^2*z + 144*b*c^2 + 96*c^3*z^3 - 192*c^3*z^2 + 48*c^3*z + 36*c^3 +
  6*c*d*z - 12*c*d + 6*c*e*z^2 - 9*c*e*z + 6*c*f*z^3 - 9*c*f*z^2 + 3*c*f

def err {R : Type*} [CommRing R] (a b c z r u : R) :=
  -96*a^4*z^6 + 384*a^4*z^5 - 576*a^4*z^4 + 384*a^4*z^3 - 96*a^4*z^2 - 192*a^3*b*z^6 +
  960*a^3*b*z^5 - 1920*a^3*b*z^4 + 2688*a^3*b*z^3 - 3552*a^3*b*z^2 + 3456*a^3*b*z - 1440*a^3*b -
  192*a^3*c*z^6 + 768*a^3*c*z^5 - 1152*a^3*c*z^4 + 1536*a^3*c*z^3 - 2688*a^3*c*z^2 +
  3072*a^3*c*z - 1344*a^3*c - 96*a^3*r*z^4 + 384*a^3*r*z^3 - 576*a^3*r*z^2 + 384*a^3*r*z -
  96*a^3*r + 48*a^3*u*z^4 - 192*a^3*u*z^3 + 288*a^3*u*z^2 - 192*a^3*u*z + 48*a^3*u -
  96*a^2*b^2*z^6 + 576*a^2*b^2*z^5 - 1440*a^2*b^2*z^4 + 2112*a^2*b^2*z^3 - 2016*a^2*b^2*z^2 +
  1152*a^2*b^2*z - 384*a^2*b^2 - 384*a^2*b*c*z^6 + 1920*a^2*b*c*z^5 - 3840*a^2*b*c*z^4 +
  5952*a^2*b*c*z^3 - 9120*a^2*b*c*z^2 + 9408*a^2*b*c*z - 4128*a^2*b*c + 192*a^2*b*r*z^4 -
  816*a^2*b*r*z^3 + 1344*a^2*b*r*z^2 - 816*a^2*b*r*z + 96*a^2*b*r + 48*a^2*b*u*z^4 -
  144*a^2*b*u*z^3 + 96*a^2*b*u*z^2 + 48*a^2*b*u*z - 48*a^2*b*u - 96*a^2*c^2*z^6 +
  384*a^2*c^2*z^5 - 576*a^2*c^2*z^4 + 2304*a^2*c^2*z^3 - 6528*a^2*c^2*z^2 + 8064*a^2*c^2*z -
  3648*a^2*c^2 + 96*a^2*c*r*z^2 - 96*a^2*c*r + 96*a^2*c*u*z^4 - 384*a^2*c*u*z^3 +
  528*a^2*c*u*z^2 - 288*a^2*c*u*z + 48*a^2*c*u - 192*a*b^2*c*z^6 + 1152*a*b^2*c*z^5 -
  2880*a*b^2*c*z^4 + 4224*a*b^2*c*z^3 - 4032*a*b^2*c*z^2 + 2304*a*b^2*c*z - 768*a*b^2*c -
  192*a*b*c^2*z^6 + 960*a*b*c^2*z^5 - 1920*a*b*c^2*z^4 + 3840*a*b*c^2*z^3 - 7584*a*b*c^2*z^2 +
  8448*a*b*c^2*z - 3936*a*b*c^2 + 192*a*b*c*r*z^4 - 864*a*b*c*r*z^3 + 1536*a*b*c*r*z^2 -
  864*a*b*c*r*z + 96*a*b*c*u*z^4 - 288*a*b*c*u*z^3 + 192*a*b*c*u*z^2 + 96*a*b*c*u*z - 96*a*b*c*u
  - 96*a*b*r^2*z^4 + 384*a*b*r^2*z^3 - 576*a*b*r^2*z^2 + 384*a*b*r^2*z - 96*a*b*r^2 +
  48*a*b*r*u*z^4 - 192*a*b*r*u*z^3 + 288*a*b*r*u*z^2 - 192*a*b*r*u*z + 48*a*b*r*u +
  1536*a*c^3*z^3 - 5376*a*c^3*z^2 + 6912*a*c^3*z - 3264*a*c^3 + 288*a*c^2*r*z^4 -
  1152*a*c^2*r*z^3 + 1920*a*c^2*r*z^2 - 1152*a*c^2*r*z + 96*a*c^2*r + 48*a*c^2*u*z^4 -
  192*a*c^2*u*z^3 + 192*a*c^2*u*z^2 - 48*a*c^2*u - 96*b^2*c^2*z^6 + 576*b^2*c^2*z^5 -
  1440*b^2*c^2*z^4 + 2112*b^2*c^2*z^3 - 2016*b^2*c^2*z^2 + 1152*b^2*c^2*z - 384*b^2*c^2 +
  576*b*c^3*z^3 - 2016*b*c^3*z^2 + 2496*b*c^3*z - 1248*b*c^3 - 48*b*c^2*r*z^3 + 192*b*c^2*r*z^2
  - 48*b*c^2*r*z - 96*b*c^2*r + 48*b*c^2*u*z^4 - 144*b*c^2*u*z^3 + 96*b*c^2*u*z^2 + 48*b*c^2*u*z
  - 48*b*c^2*u - 96*b*c*r^2*z^4 + 384*b*c*r^2*z^3 - 576*b*c*r^2*z^2 + 384*b*c*r^2*z - 96*b*c*r^2
  + 48*b*c*r*u*z^4 - 192*b*c*r*u*z^3 + 288*b*c*r*u*z^2 - 192*b*c*r*u*z + 48*b*c*r*u +
  384*c^4*z^3 - 1440*c^4*z^2 + 1920*c^4*z - 960*c^4 + 192*c^3*r*z^4 - 768*c^3*r*z^3 +
  1248*c^3*r*z^2 - 768*c^3*r*z + 96*c^3*r - 48*c^3*u*z^2 + 96*c^3*u*z - 48*c^3*u -
  24*c^2*r^2*z^4 + 96*c^2*r^2*z^3 - 144*c^2*r^2*z^2 + 96*c^2*r^2*z - 24*c^2*r^2 - 24*c*r^3*z^4 +
  96*c*r^3*z^3 - 144*c*r^3*z^2 + 96*c*r^3*z - 24*c*r^3 + 12*c*r^2*u*z^4 - 48*c*r^2*u*z^3 +
  72*c*r^2*u*z^2 - 48*c*r^2*u*z + 12*c*r^2*u - 6*r^4*z^4 + 24*r^4*z^3 - 36*r^4*z^2 + 24*r^4*z -
  6*r^4 + 6*r^3*u*z^4 - 24*r^3*u*z^3 + 36*r^3*u*z^2 - 24*r^3*u*z + 6*r^3*u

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
    (ha : H a=0) (hb : H b=0) (hc : H c=0) (hx : H x=v) :
    H (form a b c z x v) - ((3:ℕ):E)*form a b c z x v -
      (sq a c z*x^2+lin a b c z*x+con a b c*z^3) =
      lower a b c z x v + part a c * H v := by
  simp only [form,g.add,g.sub,g.neg,prodD g,power g,digit g,hz,hx,ha,hb,hc]
  norm_num [sq,lin,con,lower,part]
  ring

theorem identity (a b c z r u : E) :
    den (1-z) (2*(a+c)+z*r)*lower a b c z (z*r) (z*u) +
      num (1-z) (farNumerator a b c z) (farPotential a b c z)
        (2*(a+c)+z*r) (z*u)*part a c = z^(3+1)*err a b c z r u := by
  unfold lower part farNumerator farPotential num den err
  ring

variable [CharZero K] [CharZero E] {F : Fin (n+1) → E}

theorem pull (t : Outer P H z F a b c d e f) (h : (a+c) ≠ 0) :
    Silent P H ((sq (P.i a) (P.i c) z *
      (z^2*(P.i d+P.i e*z+P.i f*z^2) + (farExpected (P.i a) (P.i b) (P.i c) z-2*(P.i a+P.i c))^2) +
      lin (P.i a) (P.i b) (P.i c) z*(farExpected (P.i a) (P.i b) (P.i c) z-2*(P.i a+P.i c)) +
      con (P.i a) (P.i b) (P.i c)*z^3)/z^3) := by
  apply t.extra
  intro i
  have l := t.site
  have g : Value P (2*(P.i a+P.i c)) (2*(a+c)) := by
    simpa only [map_mul,map_add,map_ofNat] using P.const (2*(a+c))
  refine l.oper (J:=form (P.i a) (P.i b) (P.i c)) (A:=lower (P.i a) (P.i b) (P.i c))
    (B:=fun _ _ _ => part (P.i a) (P.i c)) (R:=err (P.i a) (P.i b) (P.i c))
    (t.orbit i) (t.close i) (t.rate i) (by simpa using P.one.sub l.vanish)
    g (mul_ne_zero two_ne_zero h)
    (differential l.law l.hz (l.constant a) (l.constant b) (l.constant c) ?_)
    (identity (P.i a) (P.i b) (P.i c) z)
    (fun _ _ j g => err_mem (P.const a).reg (P.const b).reg (P.const c).reg l.vanish.reg j g)
  rw [l.law.sub,prodD l.law,l.law.add,(l.constant a),(l.constant c),digit l.law]
  ring

theorem relation (t : Outer P H z F a b c d e f) (h : (a+c) ≠ 0)
    (balance : b*(a+c)=a*c) : (a+c)*e+2*c*d=16*(a+c)*(a-c)*(a+b+c) := by
  have l := t.site
  have i : Value P (1-z) 1 := by simpa using P.one.sub l.vanish
  have j : Value P ((1-z)^2) 1 := by simpa using i.pow 2
  have hz := i.ne one_ne_zero
  have q := l.read3 (pull t h) j
    (288*a^2*c + 576*a*c^2 + 288*c^3)
    (432*a^2*b - 144*a^2*c + 864*a*b*c - 240*a*c^2 + 3*a*d + 432*b*c^2 - 96*c^3 + 3*c*d)
    (-48*a^3 - 48*a^2*b - 48*a^2*c + 48*a*b*c + 3*a*e + 96*b*c^2 + 48*c^3 + 6*c*d + 3*c*e)
    (rest_mem (P.const a).reg (P.const b).reg (P.const c).reg l.vanish.reg
      (P.const d).reg (P.const e).reg (P.const f).reg) (by
      simp only [map_mul,map_sub,map_ofNat,map_neg,map_add,map_pow,sq,lin,rest,con,farExpected]
      field_simp
      ring)
  linear_combination (1/3)*q - (16*c) * balance

end OuterTest

end
end Three.LineWall
