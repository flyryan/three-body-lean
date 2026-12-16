module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownCheck

/-! # A kernel-oriented interval representation using three natural numbers -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

/-- A dyadic enclosure with endpoints a−b and a−b+c, in units of 2⁻⁴⁸.
Only natural-number operations appear in the reduction. -/
structure Hull where
  a : ℕ
  b : ℕ
  c : ℕ

namespace Hull
def unit : ℕ := 281474976710656
def point (i : ℕ) : Hull := ⟨i*unit,0,0⟩
def plus (x y : Hull) : Hull := ⟨x.a+y.a,x.b+y.b,x.c+y.c⟩
def minus (x y : Hull) : Hull := ⟨x.a+y.b,x.b+y.a+y.c,x.c+y.c⟩
def oppose (x : Hull) : Hull := ⟨x.b,x.a+x.c,x.c⟩
def least (i j : ℕ) := i-(i-j)
def most (i j : ℕ) := j+(i-j)
def base (x y : Hull) := x.a*y.a+x.b*y.b
def bias (x y : Hull) := x.a*y.b+x.b*y.a+x.b*y.c+y.b*x.c
def l₀ (x y : Hull) := x.b*y.c+y.b*x.c
def l₁ (x y : Hull) := x.a*y.c+y.b*x.c
def l₂ (x y : Hull) := x.b*y.c+y.a*x.c
def l₃ (x y : Hull) := x.a*y.c+y.a*x.c+x.c*y.c
def least4 (x y : Hull) :=
  least (least (l₀ x y) (l₁ x y)) (least (l₂ x y) (l₃ x y))
def most4 (x y : Hull) :=
  most (most (l₀ x y) (l₁ x y)) (most (l₂ x y) (l₃ x y))
def times (x y : Hull) : Hull :=
  let m := bias x y
  let u := base x y+(unit-m%unit)
  let l := (u+least4 x y)/unit
  let h := (u+most4 x y+unit-1)/unit
  ⟨l,m/unit+1,h-l⟩
def reciprocal (x : Hull) : Hull :=
  let l := unit*unit/(x.a+x.c-x.b)
  let h := (unit*unit+(x.a-x.b)-1)/(x.a-x.b)
  ⟨l,0,h-l⟩
def above (x : Hull) := decide (x.b<x.a)
def below (x : Hull) := decide (x.a+x.c<x.b)
def misses (x : Hull) := x.above || x.below
instance {n : ℕ} : OfNat Hull n := ⟨point n⟩
instance : Add Hull := ⟨plus⟩
instance : Sub Hull := ⟨minus⟩
instance : Mul Hull := ⟨times⟩
instance : Neg Hull := ⟨oppose⟩
instance : Div Hull := ⟨fun x y => times x y.reciprocal⟩
def power (x : Hull) : ℕ → Hull
  | 0 => 1
  | 1 => x
  | n+2 => power x (n+1)*x
instance : Pow Hull ℕ := ⟨power⟩

/-- Interpret the three natural coordinates as the original dyadic endpoints. -/
def band (x : Hull) : Band := ⟨(x.a:ℤ)-x.b,(x.a:ℤ)+x.c-x.b⟩

def get (x : Band) : Hull := ⟨x.lo.toNat,(-x.lo).toNat,(x.hi-x.lo).toNat⟩

lemma get_ok {x : Band} {y : ℝ} (h : x.contains y) : (get x).band=x := by
  have he : x.lo≤x.hi := by exact_mod_cast h.1.trans h.2
  cases x
  simp only [get,band,Band.mk.injEq] at he ⊢
  omega

lemma zero : (0:Hull).band=0 := by rfl
lemma one : (1:Hull).band=1 := by rfl

lemma numeral (i : ℕ) [i.AtLeastTwo] :
    (OfNat.ofNat i : Hull).band=OfNat.ofNat i := by
  change (point i).band=Band.point i
  simp only [point,band,Band.point,Nat.cast_zero,Nat.cast_mul,sub_zero,add_zero]
  rfl

lemma band_add (x y : Hull) : (x+y).band=x.band+y.band := by
  change (plus x y).band=Band.plus _ _
  simp only [plus,band,Band.plus,Nat.cast_add]
  congr 1 <;> omega

lemma band_sub (x y : Hull) : (x-y).band=x.band-y.band := by
  change (minus x y).band=Band.minus _ _
  simp only [minus,band,Band.minus,Nat.cast_add]
  congr 1 <;> omega

lemma band_neg (x : Hull) : (-x).band= -x.band := by
  change (oppose x).band=Band.neg _
  simp only [oppose,band,Band.neg,Nat.cast_add]
  congr 1 <;> omega

lemma band_above (x : Hull) : x.above=x.band.above := by
  apply Bool.eq_iff_iff.mpr
  change decide (x.b<x.a)=true ↔ decide ((0:ℤ) < (x.a:ℤ)-x.b)=true
  rw [decide_eq_true_eq,decide_eq_true_eq]
  omega

lemma band_below (x : Hull) : x.below=x.band.below := by
  apply Bool.eq_iff_iff.mpr
  change decide (x.a+x.c<x.b)=true ↔ decide ((x.a:ℤ)+x.c-x.b<0)=true
  rw [decide_eq_true_eq,decide_eq_true_eq]
  omega

lemma band_misses (x : Hull) : x.misses=x.band.misses := by
  rw [misses,Band.misses,band_above,band_below]

end Hull

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
