module

public import LineRecast.Motion

@[expose] public section
namespace LineRecast
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon


/-- One evaluation supplies the three necessary equations. -/
structure Three (R : Type) where
  six : R
  nine : R
  ten : R

variable {R : Type} [Zero R] [Add R] [Sub R] [Mul R]

def compute (C : ℤ→R) (b : Bool) (t h l : R) : Three R :=
  let x:=tip C b t h l
  let m:=x.ordinary (C 1) (C 34)
  ⟨x.sixth C,small (run C m false),full (run C m true)⟩

def Vanish (v : Three R) := v.six=0 ∧ v.nine=0 ∧ v.ten=0

open LinePack
open EqualStep.Pack (Site)
variable {s : Site} {K : Type} [Field K] {X : List K}

def values (b : Bool) (t h l : Cell s) :=
  compute (scalar s) b t h l

def Pass (b : Bool) (t h l : K) := Vanish (compute Int.cast b t h l)

structure Fits (X : List K) (v : Three (Cell s)) : Prop where
  six : Sound X v.six 0
  nine : Sound X v.nine 0
  ten : Sound X v.ten 0

variable {t h l : Cell s} {u v w : K}

theorem fit {b : Bool} (a : Sound X t u) (e : Sound X h v) (i : Sound X l w)
    (p : Pass b u v w) : Fits X (values b t h l) := by
  have q (z : ℤ) : (link s X).ok (scalar s z) (z:K) := const s X z
  have r:=transport q a e i b
  have g:=r.ordinary q (q 34)
  obtain ⟨e₀,e₁,e₂⟩:=p
  refine ⟨?_,?_,?_⟩
  · rw [←e₀]
    exact r.sixth q
  · rw [←e₁]
    exact g.check1 q false
  · rw [←e₂]
    exact g.check2 q

theorem sound_cast (z : ℤ) : Sound X (scalar s z) (z:K) := const s X z

lemma sound_one : Sound X (scalar s 1) 1 :=
  (sound_cast _).congr Int.cast_one

end

end LineRecast
