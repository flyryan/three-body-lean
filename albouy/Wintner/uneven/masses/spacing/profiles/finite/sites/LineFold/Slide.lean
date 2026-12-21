module

public import LineFold.Escape
public import LineFold.Scene

@[expose] public section
namespace LineFold
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon LineRecast LineGuard LineSeries


open LineChart (Frame)
variable {A : ValuationSubring ℝ} [CharP (FieldAt A) 67] {G : Frame}

lemma Near.varying (n : Near A G) (b : Bool) {t r h l : ℝ} {a : F} {x y : Tangent}
    (u : Red A t a) (j : Red A r a)
    (v : Diff A (t-r) (h,h) x) (w : Diff A (t-r) (l,l) y) :
    Moves (difference A (t-r)) (join (draft G b t h l) (draft G b r h l))
      (LineRecast.tip Tangent.number b (Tangent.vary a) x y) := by
  unfold draft
  rw [←twin_start]
  refine Tracks.moves ?_ w
  have o:=fixed (e:=t-r) (firstSite (A:=A))
  have i:=fixed (e:=t-r) (inward (A:=A))
  have z:=(difference A (t-r)).zero
  refine ⟨o,fixed half_reduces,fixed (thirdSite n),fixed (lastSite n),
    fun k m=>fixed (n.gap k m),fun k=>?_,?_,?_,?_,?_⟩
  · let f:=difference A (t-r)
    exact f.plus (f.times (fixed (n.B k)) v) (f.times (fixed (n.C k)) w)
  all_goals cases b <;> first | exact moving u j | exact o | exact i | exact z

def clear (G : Frame) (b : Bool) (r : ℝ) : Prop :=
  ∀ i, polar (draft G b r 1 0) (draft G b r 0 1) i=0

def stable (G : Frame) (b : Bool) (t h : ℝ) : Prop :=
  ∀ i, polar (draft G b t 1 0) (draft G b t h 1) i=
    polar (draft G b t 1 0) (draft G b t 0 1) i

lemma obstruction (n : Near A G) {b : Bool} {a x : F} {t h r : ℝ}
    (w : good b a x) (p : Red A t a) (q : Red A h x) (j : Red A r a)
    (k : clear G b r) (g : stable G b t h) (z : FitsAll (draft G b t h 1)) : False := by
  have e : Diff A (t-r) (0,0) 0 := (difference A (t-r)).zero
  have o := fixed (e:=t-r) (firstSite (A:=A))
  obtain ⟨s,u,v⟩:=divided (n.varying b p j o e) (n.varying b p j e o) g k
  have vt : ∀ i, Red A (s i) (shadow b a i) := v
  exact beside z (n.atPoint b p q Red.one) (n.atPoint b p Red.one Red.zero)
    u vt w.1 w.2.1 w.2.2.1 w.2.2.2

lemma regular (n : Near A G) {t h : ℝ}
    (p : Red A t (-7)) (q : Red A h 23) (z : FitsAll (draft G false t h 1)) : False :=
  away z (n.atPoint false p q Red.one) jam7.1 jam7.2

end

end LineFold
