module

public import LineFold.Place
public import LineFold.Twin

@[expose] public section
namespace LineFold
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon LineRecast LineGuard LineSeries


open Four (Label)
open LineChart (List4 Frame)

/-- The first two coordinates of T,W are both zero. The two cases
are (1,t),(0,1) and (t,1),(-1,0) on the remaining coordinates. -/
def scene (G : Frame) (b : Bool) (t : ℝ) (m : List4 ℝ) : Diagram ℝ where
  unit:=1
  half:=1/2
  u:=G.u
  v:=G.v
  gap i j:=(G.X j-G.X i)⁻¹
  mass:=m
  d:=if b then t else 1
  t:=if b then 1 else t
  e:=if b then -1 else 0
  g:=if b then 0 else 1

def blend (G : Frame) (h l : ℝ) : List4 ℝ := fun i=>G.B i*h+G.C i*l

def draft (G : Frame) (b : Bool) (t h l : ℝ) : Start ℝ :=
  (scene G b t (blend G h l)).start l

def invGap : Matrix Label Label ℤ :=
  !![0,34,45,56;33,0,1,17;22,66,0,45;11,50,22,0]

def leftMass : List4 ℤ := ![55,4,42,33]
def rightMass : List4 ℤ := ![38,55,1,37]

variable {A : ValuationSubring ℝ} [CharP (FieldAt A) 67] {G : Frame}

lemma half_reduces : Red A (1/2) (Int.cast 34) := by
  rw [show (Int.cast 34:F)=1/2 by decide +kernel]
  exact Red.one.div (.nat 2) (by decide)

lemma Near.gap (h : Near A G) (i j : Label) :
    Red A (G.X j-G.X i)⁻¹ (Int.cast (invGap i j)) := by
  rw [show (Int.cast (invGap i j):F)=(nodes j-nodes i)⁻¹ from
    (show ∀ i j,(Int.cast (invGap i j):F)=(nodes j-nodes i)⁻¹ by decide +kernel) i j]
  by_cases k:i=j
  · subst j
    rw [sub_self,sub_self,inv_zero,inv_zero]
    exact Red.zero
  rw [←one_div,←one_div]
  exact Red.one.div ((h.base j).sub (h.base i)) (apart i j k)

lemma Near.B (h : Near A G) (i : Label) : Red A (G.B i) (Int.cast (leftMass i)) := by
  rw [show (Int.cast (leftMass i):F)=bRow i from
    (show ∀ i,(Int.cast (leftMass i):F)=bRow i by decide +kernel) i]
  exact h.atB i

lemma Near.C (h : Near A G) (i : Label) : Red A (G.C i) (Int.cast (rightMass i)) := by
  rw [show (Int.cast (rightMass i):F)=cRow i from
    (show ∀ i,(Int.cast (rightMass i):F)=cRow i by decide +kernel) i]
  exact h.atC i

lemma firstSite : Red A (1:ℝ) (Int.cast 1) := by rw [Int.cast_one];exact Red.one
lemma thirdSite (h : Near A G) : Red A G.u (Int.cast 3) := by rw [Int.cast_ofNat];exact h.x
lemma lastSite (h : Near A G) : Red A G.v (Int.cast 6) := by rw [Int.cast_ofNat];exact h.y
lemma inward : Red A (-1:ℝ) (Int.cast (-1)) := by rw [Int.cast_neg,Int.cast_one];exact Red.one.neg

lemma Near.over (n : Near A G) (b : Bool) {t h l : ℝ} {a x y : FieldAt A}
    (u : Over A t a) (v : Over A h x) (w : Over A l y) :
    Moves (scale A) (draft G b t h l) (LineRecast.tip Int.cast b a x y) := by
  refine Tracks.moves ?_ w
  have e:=red_iff.mp (firstSite (A:=A))
  refine ⟨e,red_iff.mp half_reduces,red_iff.mp (thirdSite n),red_iff.mp (lastSite n),
    fun i j=>red_iff.mp (n.gap i j),fun i=>Over.add ((red_iff.mp (n.B i)).mul v)
      ((red_iff.mp (n.C i)).mul w),?_,?_,?_,?_⟩
  all_goals cases b <;> first | exact u | exact e | exact red_iff.mp inward | exact Over.zero

lemma Near.atPoint (n : Near A G) (b : Bool) {t h l : ℝ} {a x y : F}
    (u : Red A t a) (v : Red A h x) (w : Red A l y) :
    Moves (reduce A) (draft G b t h l) (LineRecast.tip Int.cast b a x y) := by
  refine Tracks.moves ?_ w
  refine ⟨firstSite,half_reduces,thirdSite n,lastSite n,n.gap,
    fun i=>Red.add ((n.B i).mul v) ((n.C i).mul w),?_,?_,?_,?_⟩
  all_goals cases b <;> first | exact u | exact firstSite | exact inward | exact Red.zero

end

end LineFold
