module

public import LineHinge.Vanishing

@[expose] public section
namespace LineHinge
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon LineRecast LineGuard LineSeries

open LineFold

def constPair (z : ℤ) : ℝ × ℝ := (z,z)
def two (b : Start (ℝ × ℝ)) :=
  small (run constPair (b.ordinary (constPair 1) (1/2,1/2)) false)

lemma split_at (a b : Start ℝ) :
    (join a b).sixth constPair=(a.sixth Int.cast,b.sixth Int.cast) ∧
      two (join a b)=(short a,short b) := by
  have x : Moves fst (join a b) a:=⟨rfl,fun _ _ _=>rfl⟩
  have y : Moves snd (join a b) b:=⟨rfl,fun _ _ _=>rfl⟩
  have k (z : ℤ) : fst.ok (constPair z) (Int.cast z):=rfl
  have j (z : ℤ) : snd.ok (constPair z) (Int.cast z):=rfl
  have f:=x.ordinary k (r:=(1/2,1/2)) (s:=1/2) rfl
  have g:=y.ordinary j (r:=(1/2,1/2)) (s:=1/2) rfl
  refine ⟨Prod.ext (x.sixth k) (y.sixth j),?_⟩
  have u : (two (join a b)).1=small (run Int.cast (a.ordinary (Int.cast 1) (1/2)) false) :=
    f.check1 k false
  have v : (two (join a b)).2=small (run Int.cast (b.ordinary (Int.cast 1) (1/2)) false) :=
    g.check1 j false
  simp only [Int.cast_one] at u v
  exact Prod.ext u v

variable {A : ValuationSubring ℝ} [CharP (FieldAt A) 67] {e : ℝ}

/-- Record both divided differences. The hypothesis and conclusion still
make sense when the first and second inputs coincide. -/
lemma slopes {a b : Start ℝ} {t l : Tangent} {g k : F}
    (w : Moves (difference A e) (join a b) (chart Tangent.number t (Tangent.number 1) l))
    (spec : atPole t l=(g,k)) :
    ∃ u v : ℝ, Red A u g ∧ Red A v k ∧
      a.sixth Int.cast-b.sixth Int.cast=e*u ∧ short a-short b=e*v := by
  have c (z : ℤ) : (difference A e).ok (constPair z) (Tangent.number z):=fixed (red_int z)
  have h : (difference A e).ok (1/2,1/2) (Tangent.number 34):=fixed half_reduces
  have r:=w.sixth c
  have s:= (w.ordinary c h).check1 c false
  change (difference A e).ok (two (join a b)) _ at s
  rw [(split_at a b).1] at r
  rw [(split_at a b).2] at s
  obtain ⟨u,p,q⟩:=Diff.split r
  obtain ⟨v,y,z⟩:=Diff.split s
  refine ⟨u,v,?_,?_,q,z⟩
  · rw [←show (atPole t l).1=g from congrArg Prod.fst spec]
    exact p
  rw [←show (atPole t l).2=k from congrArg Prod.snd spec]
  exact y

end

end LineHinge
