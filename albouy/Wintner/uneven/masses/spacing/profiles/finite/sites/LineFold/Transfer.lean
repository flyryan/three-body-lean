module

public import LineFold.Compensate

@[expose] public section
namespace LineFold
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon LineRecast LineGuard LineSeries


def scale (A : ValuationSubring ℝ) : Link ℝ (FieldAt A) :=
  ⟨Over A,Over.zero,Over.add,Over.sub,Over.mul⟩

def reduce (A : ValuationSubring ℝ) [CharP (FieldAt A) 67] : Link ℝ F :=
  ⟨Red A,Red.zero,Red.add,Red.sub,Red.mul⟩

variable {A : ValuationSubring ℝ} [CharP (FieldAt A) 67]

lemma red_int (z : ℤ) : Red A z z := by
  unfold Red
  rw [map_intCast]
  exact Over.int z

lemma red_eq {x : ℝ} {v : F} (a : Red A x v) (h : x=0) : v=0 :=
  (prime (FieldAt A)).injective (a.eq (show Red A 0 0 from Red.zero) h)

lemma red_ne {x : ℝ} {v : F} (a : Red A x v) (h : v≠0) : x≠0 :=
  fun y=>h (red_eq a y)

lemma red_iff {x : ℝ} {z : ℤ} : Red A x z ↔ Over A x z := by
  unfold Red
  rw [map_intCast]

lemma pass {A : ValuationSubring ℝ} [CharP (FieldAt A) 67] {b : Bool}
    {a x l : FieldAt A} {s : Start ℝ} (h : FitsAll s)
    (w : Moves (scale A) s (tip Int.cast b a x l)) :
    Pass b a x l := by
  have c (z : ℤ) : (scale A).ok (Int.cast z) (Int.cast z) := Over.int z
  have h₂ : Over A (1/2) 34 := by
    have y : Over A 2 2 := by simpa using (Over.nat (A:=A) 2)
    have m : (67:FieldAt A)=0:=by simpa using CharP.cast_eq_zero (FieldAt A) 67
    have k : (1:FieldAt A)=34*2 := by linear_combination -m
    have z : (2:FieldAt A)≠0 := by intro hz;rw [hz,mul_zero] at k;exact one_ne_zero k
    have:=Over.one.div y z
    rwa [show (1:FieldAt A)/2=34 from (div_eq_iff z).2 k] at this
  have r:=w.ordinary c (s:=Int.cast 34) (r:=1/2) (by
    change Over A (1/2) (Int.cast 34)
    simpa using h₂)
  obtain ⟨a₀,a₁,a₂⟩:=h.ordinary
  exact ⟨Over.eq (w.sixth c) Over.zero a₀,Over.eq (r.check1 c false) Over.zero a₁,
    Over.eq (r.check2 c) Over.zero a₂⟩

lemma contradiction {a : Bench ℝ} {b : Bench F} (h : Rules Int.cast a)
    (w : Along (reduce A) a b) (e : rejects b) : False :=
  e (red_eq (w.check1 (C:=Int.cast) (D:=Int.cast) (fun z=>red_int z) false) h.1)

end

end LineFold
