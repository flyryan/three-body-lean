module

public import LineArea.Volume

@[expose] public section
namespace LineArea
noncomputable section
open scoped Matrix Classical
open LineJet Finset


open LineBasis
/-- The seventh and sixth order relations in the normalization with
the clock multiplier absorbed in the masses. -/
def tilt {R : Type} [CommRing R] (b n k q : R) :=
  b * (-48*n + 3*k + 40*q)

def height {R : Type} [CommRing R] (b l n k q v d : R) :=
  b * (-1860*l*n + 160*l*k + 88*n*n + 44*n*k - 7*k*k -
    1600*l*q + 1600*n*q + 4800*d + 4800*q*q + 7200*v)

def pitch (A : Axes) :=
  tilt (1/120) (-(A.sample 1 0 .second)) (-(A.sample 0 1 .third)) (A.sample 3 0 .third)

def last (A : Axes) :=
  height (1/1200) A.rate (-(A.sample 1 0 .second)) (-(A.sample 0 1 .third))
    (A.sample 3 0 .third) (A.sample 4 0 .third) (A.sample 1 0 .first)

def table (A : Axes) := A.data 1 (pitch A) (last A) 1 4

def test (A : Axes) (n : ℕ) := LineJet.count (path (table A)) n

open LineJet.Expr

lemma pitch_eq (A : Axes) : LineSpan.slope A.code 1=pitch A := by
  simp only [LineSpan.slope,LineSpan.pt,eval_add,eval_mul,eval_rat,atom17,atom19,
    pitch,tilt,Axes.code]
  push_cast
  ring

lemma last_eq (A : Axes) : LineSpan.width A.code 1=last A := by
  simp only [LineSpan.width,LineSpan.wt,eval_add,eval_mul,eval_pow,eval_rat,atom13,atom17,atom19,
    last,height,Axes.code]
  push_cast
  ring

lemma pass {A : Axes} {p w : ℝ} {x : Positions} (h : A.Fit)
    (q : Law (A.data 1 p w 1 4) x) (n : ℕ) : test A n=0 := by
  have hp := LineSpan.pitch_law (Axes.ready h) q one_ne_zero
  have hw := LineSpan.width_law (Axes.ready h) q one_ne_zero
  rw [pitch_eq] at hp
  rw [last_eq] at hw
  subst p w
  exact vanishes q n

variable {ι : Type} {a : Axis ι} {A : ι→Axes}

structure MomentBound (a : Axis ι) (A : ι→Axes) : Prop where
  rate : Grade a 1 0 (fun z=>(A z).rate)
  sample : ∀ i j k, Grade a (1+j+3*k) (cost i) (fun z=>(A z).sample j k i)

lemma Grade.neg {n k : ℕ} {f : ι→ℝ} (h : Grade a n k f) :
    Grade a n k (fun x=> -f x) := by
  simpa using h.scale (-1)

lemma MomentBound.pitch (b : MomentBound a A) :
    Grade a 1 0 (fun z=>LineArea.pitch (A z)) := by
  have l := ((b.sample .second 1 0).move (m:=1) (j:=0) (by decide)).neg
  have k := ((b.sample .third 0 1).move (m:=1) (j:=0) (by decide)).neg
  have q := (b.sample .third 3 0).move (m:=1) (j:=0) (by decide)
  exact (((l.scale (-48)).add (k.scale 3)).add (q.scale 40)).scale (1/120)

lemma MomentBound.last (b : MomentBound a A) :
    Grade a 2 0 (fun z=>LineArea.last (A z)) := by
  have l := b.rate
  have n := ((b.sample .second 1 0).move (m:=1) (j:=0) (by decide)).neg
  have k := ((b.sample .third 0 1).move (m:=1) (j:=0) (by decide)).neg
  have q := (b.sample .third 3 0).move (m:=1) (j:=0) (by decide)
  have v := (b.sample .third 4 0).move (m:=2) (j:=0) (by decide)
  have d := (b.sample .first 1 0).move (m:=2) (j:=0) (by decide)
  have w₁ := (((l.scale (-1860)).mul n).add ((l.scale 160).mul k)).add ((n.scale 88).mul n)
  have w₂ := ((w₁.add ((n.scale 44).mul k)).sub ((k.scale 7).mul k)).sub ((l.scale 1600).mul q)
  have w₃ := ((w₂.add ((n.scale 1600).mul q)).add (d.scale 4800)).add ((q.scale 4800).mul q)
  exact (w₃.add (v.scale 7200)).scale (1/1200)

theorem MomentBound.result (b : MomentBound a A) (n : ℕ) :
    Grade a n 5 (fun z=>test (A z) n) := by
  have h : Inputs a (fun z=>table (A z)) :=
    ⟨Grade.const _ _ le_rfl,b.pitch,Grade.const _ _ le_rfl,
     Grade.const _ _ le_rfl,b.last,b.rate,fun i j k=>b.sample i j k⟩
  exact degree h n

end

end LineArea
