module

public import LinePack.Certify

@[expose] public section
noncomputable section
namespace LinePack
open LineGuard LineSeries Four Finset
open scoped Matrix Classical
open EqualStep.Pack (Site fits digits room joint upper promote fits_digits)
variable {K : Type} [Field K] [CharP K 67]

abbrev Lin := ℕ × ℕ
abbrev Quad := ℕ × ℕ × ℕ
abbrev Cubic := ℕ × ℕ × ℕ × ℕ
abbrev Fourth := ℕ × ℕ × ℕ × ℕ × ℕ
def linear {R : Type} [CommRing R] (f : Lin) (a e : R) := f.1*a+f.2*e
def quadratic {R : Type} [CommRing R] (f : Quad) (a e : R) :=
  f.1*a^2+f.2.1*a*e+f.2.2*e^2
def cubic {R : Type} [CommRing R] (f : Cubic) (a e : R) :=
  f.1*a^3+f.2.1*a^2*e+f.2.2.1*a*e^2+f.2.2.2*e^3
def fourth {R : Type} [CommRing R] (f : Fourth) (a e : R) :=
  f.1*a^4+f.2.1*a^3*e+f.2.2.1*a^2*e^2+f.2.2.2.1*a*e^3+f.2.2.2.2*e^4

/-- Every verified calculation is an identity of polynomials in the two
scales, before either one is specialized. -/
theorem Plan.report {p : Plan} (h : p.check=true)
    (X : List (Bi K)) {U Z W : Bi K} {k : ℕ}
    (ha : tag p.site.radix X p.x=Bi.A) (he : tag p.site.radix X p.e=Bi.E)
    (hu : readAt p.site.radix X p.pitch=U) (hz : readAt p.site.radix X p.width=Z)
    (hf : tag p.site.radix X p.front=Bi.E^3*Bi.A^k)
    (hw : readAt p.site.radix X p.expected=W) :
    output ((p.body.map (prime K)).expand U Z) p.n = Bi.E^3 * Bi.A^k * W := by
  have v:=p.correct h (Bi.base.comp (prime K)) X
  rw [ha,he,hu,hz,hf,hw] at v
  exact v

end LinePack
