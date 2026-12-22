module

public import LineFold.Exclude

@[expose] public section
namespace LineHinge
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon LineRecast LineGuard LineSeries

open Four (Label)
variable {R S : Type} [Zero R] [Add R] [Sub R] [Mul R] [Zero S] [Add S] [Sub S] [Mul S]

/-- The coordinate chart at 0,2,4,6 modulo 67. The columns are the
inverse images of the constant column and the negative site column. -/
def gaps : Matrix Label Label ℤ :=
  !![0,34,17,56;33,0,34,17;50,33,0,34;11,50,33,0]

def leftMass : Label → ℤ := ![55,11,56,12]
def rightMass : Label → ℤ := ![48,47,46,43]

def stencil (C : ℤ→R) (t h l : R) : Diagram R where
  unit:=C 1
  half:=C 34
  u:=C 4
  v:=C 6
  gap i j:=C (gaps i j)
  mass i:= C (leftMass i)*h+C (rightMass i)*l
  d:=C 1
  t:=t
  e:=0
  g:=C 1

def chart (C : ℤ→R) (t h l : R) := (stencil C t h l).start l

theorem convert_chart {f : Link R S} {C : ℤ→R} {D : ℤ→S} (h : ∀ z,f.ok (C z) (D z))
    {r m l : R} {s n k : S} (u : f.ok r s) (v : f.ok m n) (w : f.ok l k) :
    Moves f (chart C r m l) (chart D s n k) := by
  apply Tracks.moves _ w
  exact ⟨h 1,h 34,h 4,h 6,fun i j=>h _,fun i=>f.plus (f.times (h _) v)
    (f.times (h _) w),h 1,u,f.zero,h 1⟩

def evaluate (C : ℤ→R) (t h l : R) : Three R :=
  let x:=chart C t h l
  let m:=x.ordinary (C 1) (C 34)
  ⟨x.sixth C,small (run C m false),full (run C m true)⟩

open LinePack
open EqualStep.Pack (Site)
variable {s : Site} {K : Type} [Field K] {X : List K}

def entries (t h l : Cell s) := evaluate (scalar s) t h l
def Satisfies (t h l : K) := Vanish (evaluate Int.cast t h l)

variable {t h l : Cell s} {u v w : K}

theorem transfer (a : Sound X t u) (e : Sound X h v) (i : Sound X l w)
    (p : Satisfies u v w) : Fits X (entries t h l) := by
  have q (z : ℤ) : (link s X).ok (scalar s z) (z:K) := const s X z
  have r:=convert_chart q a e i
  have g:=r.ordinary q (q 34)
  obtain ⟨e₀,e₁,e₂⟩:=p
  refine ⟨?_,?_,?_⟩
  · rw [←e₀]
    exact r.sixth q
  · rw [←e₁]
    exact g.check1 q false
  · rw [←e₂]
    exact g.check2 q

end

end LineHinge
