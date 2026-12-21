module

public import LineFold.Difference

@[expose] public section
namespace LineFold
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon LineRecast LineGuard LineSeries


/-- Evaluate both arguments of a divided difference in one diagram. -/
def twin (x y : Diagram ℝ) : Diagram (ℝ×ℝ) :=
  ⟨(x.unit,y.unit),(x.half,y.half),(x.u,y.u),(x.v,y.v),
    fun i j=>(x.gap i j,y.gap i j),fun i=>(x.mass i,y.mass i),
    (x.d,y.d),(x.t,y.t),(x.e,y.e),(x.g,y.g)⟩

def join (s t : Start ℝ) : Start (ℝ×ℝ) :=
  ⟨(s.rate,t.rate),fun i j c=>(s.raw i j c,t.raw i j c)⟩

def fst : Link (ℝ×ℝ) ℝ where
  ok x y := x.1=y
  zero := rfl
  plus := congrArg₂ (·+·)
  minus := congrArg₂ (·-·)
  times := congrArg₂ (·*·)

def snd : Link (ℝ×ℝ) ℝ where
  ok x y := x.2=y
  zero := rfl
  plus := congrArg₂ (·+·)
  minus := congrArg₂ (·-·)
  times := congrArg₂ (·*·)

theorem twin_start (x y : Diagram ℝ) (r s : ℝ) :
    (twin x y).start (r,s) = join (x.start r) (y.start s) := by
  have f : Tracks fst (twin x y) x :=
    ⟨rfl,rfl,rfl,rfl,fun _ _=>rfl,fun _=>rfl,rfl,rfl,rfl,rfl⟩
  have g : Tracks snd (twin x y) y :=
    ⟨rfl,rfl,rfl,rfl,fun _ _=>rfl,fun _=>rfl,rfl,rfl,rfl,rfl⟩
  have l := f.moves (r:=(r,s)) (s:=r) rfl
  have k := g.moves (r:=(r,s)) (s:=s) rfl
  have h : ((twin x y).start (r,s)).raw = (join (x.start r) (y.start s)).raw :=
    funext fun i=>funext fun j=>funext fun c=>Prod.ext (l.raw i j c) (k.raw i j c)
  exact congrArg (Start.mk (r,s)) h

variable {A : ValuationSubring ℝ} [CharP (FieldAt A) 67] {e : ℝ}

theorem diff_polar {u v w r : Start ℝ} {x y : Start Tangent}
    (l : Moves (difference A e) (join u v) x)
    (k : Moves (difference A e) (join w r) y) (i : ℕ) :
    Diff A e (polar u w i,polar v r i) (polar x y i) :=
  (difference A e).minus
    ((difference A e).times (l.raw 1 0 .third) (k.raw i 0 .third))
    ((difference A e).times (k.raw 1 0 .third) (l.raw i 0 .third))

theorem divided {s u v w r : Start ℝ} {x y : Start Tangent}
    (l : Moves (difference A e) (join u v) x)
    (k : Moves (difference A e) (join w r) y)
    (c : ∀ i,polar u s i=polar u w i) (z : ∀ i,polar v r i=0) :
    ∃ q : ℕ→ℝ, Secant s u e q ∧ ∀ i,Red A (q i) (polar x y i).slope := by
  choose q d b using fun i=>(diff_polar l k i).split
  refine ⟨q,⟨fun i=>?_⟩,d⟩
  have f : polar u w i-polar v r i=e*q i := b i
  rw [z,sub_zero,← c] at f
  exact f

end

end LineFold
