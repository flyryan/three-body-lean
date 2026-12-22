module

public import LineHinge.Entries

@[expose] public section
namespace LineHinge
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon LineRecast LineGuard LineSeries

/-- For these seven moment components or the rate, at least one
factor occurs in every term of the three eighth-order coefficients. -/
lemma vanishes (b : Bench ℝ)
    (h : b.value 13=0) (a23 : b.value 23=0)
    (a31 : b.value 31=0)
    (a43 : b.value 43=0)
    (a53 : b.value 53=0)
    (a61 : b.value 61=0)
    (a127 : b.value 127=0)
    (a149 : b.value 149=0) :
    small (run Int.cast b false)=0 := by
  let v:=LineRecast.code b.one (Int.cast : ℤ→ℝ) b.gain b.value
  have m : v 0 v8=0 := by
    simp only [v,v8,LineRecast.code,words,h,a23,a31,a43,a53,mul_zero,zero_mul,add_zero]
  have n : v 1 f8=0 := by
    simp only [v,f8,LineRecast.code,words,h,a23,a31,a43,a61,a127,a149,mul_zero,zero_mul,add_zero]
  have o : v 0 u8=0 := by
    simp only [v,u8,LineRecast.code,words,a31,a43,mul_zero,zero_mul,add_zero]
  let s:=run Int.cast b false
  change s.u*initial s+mixed s*(s.b*s.v-s.f*s.s)=0
  have k : s.v=0:=m
  have j : s.f=0:=n
  have r : s.u=0:=o
  simp only [r,k,j,zero_mul,mul_zero,sub_zero,add_zero]

def short (x : Start ℝ) := small (run Int.cast (x.ordinary 1 (1/2)) false)

lemma Parity.short_eq {b : Start ℝ} {q : ℝ} (a : Parity b q) : short b=0 :=
  vanishes _ a.rate a.entry23 a.entry31 a.entry43 a.entry53 a.entry61 a.entry127 a.entry149

lemma checking {s : Start ℝ} (h : LineFold.FitsAll s) :
    s.sixth Int.cast=0 ∧ short s=0 := by
  have k:=h.ordinary
  refine ⟨k.1,?_⟩
  simpa only [short,Int.cast_one] using k.2.1

end

end LineHinge
