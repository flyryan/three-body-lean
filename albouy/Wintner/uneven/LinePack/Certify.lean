module

public import LinePack.Compute

@[expose] public section
namespace LinePack
open LineGuard LineSeries Four Finset
open scoped Matrix Classical
open EqualStep.Pack (Site fits digits room joint upper promote fits_digits)
variable {K : Type} [CommRing K]

/- The expected result consists of a common monomial and a short list of
correction terms. Degree limits and the absolute budget are checked for each row. -/
structure Plan where
  site : Site
  fuel : ℕ
  body : Seed F
  n : ℕ
  x : ℕ
  e : ℕ
  pitch : Terms
  width : Terms
  front : ℕ
  expected : Terms

namespace Plan

def error (p : Plan) : Cell p.site :=
  let s:=p.site
  output (program p.body (atom s p.x 1) (atom s p.e 1)
    (pack s p.pitch) (pack s p.width)) p.n - atom s p.front 1 * pack s p.expected

def check (p : Plan) := verify p.fuel p.error

theorem correct [CharP K 67] (p : Plan) (h : p.check=true)
    (f : F →+* K) (X : List K) :
    output ((p.body.map f).change (tag p.site.radix X p.x) (tag p.site.radix X p.e)
      (readAt p.site.radix X p.pitch) (readAt p.site.radix X p.width)) p.n =
      tag p.site.radix X p.front * readAt p.site.radix X p.expected := by
  exact (compute f p.body (unit p.site X p.x) (unit p.site X p.e)
    (reads _ X p.pitch) (reads _ X p.width) p.n).same
      ((unit p.site X p.front).mul (reads _ X p.expected)) h

end Plan

end LinePack
