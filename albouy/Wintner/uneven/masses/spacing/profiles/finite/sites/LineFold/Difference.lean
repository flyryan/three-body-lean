module

public import LineFold.Transfer

@[expose] public section
namespace LineFold
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon LineRecast LineGuard LineSeries


variable {A : ValuationSubring ℝ} [CharP (FieldAt A) 67] {e : ℝ}

/-- A pair of lifts with prescribed common reduction and a divided
difference. No division by the parameter is used, even when it is zero. -/
structure Diff (A : ValuationSubring ℝ) [CharP (FieldAt A) 67] (e : ℝ)
    (x : ℝ×ℝ) (a : Tangent) : Prop where
  left : Red A x.1 a.val
  right : Red A x.2 a.val
  split : ∃ k:ℝ,Red A k a.slope ∧ x.1-x.2=e*k

def difference (A : ValuationSubring ℝ) [CharP (FieldAt A) 67] (e : ℝ) :
    Link (ℝ×ℝ) Tangent where
  ok := Diff A e
  zero := ⟨Red.zero,Red.zero,0,Red.zero,by change (0:ℝ)-0=e*0;ring⟩
  plus := by
    intro x a y b u v
    obtain ⟨r,k,h⟩:=u.split
    obtain ⟨s,l,j⟩:=v.split
    refine ⟨u.left.add v.left,u.right.add v.right,r+s,k.add l,?_⟩
    change x.1+y.1-(x.2+y.2)=e*(r+s)
    linear_combination h+j
  minus := by
    intro x a y b u v
    obtain ⟨r,k,h⟩:=u.split
    obtain ⟨s,l,j⟩:=v.split
    refine ⟨u.left.sub v.left,u.right.sub v.right,r-s,k.sub l,?_⟩
    change x.1-y.1-(x.2-y.2)=e*(r-s)
    linear_combination h-j
  times := by
    intro x a y b u v
    obtain ⟨r,k,h⟩:=u.split
    obtain ⟨s,l,j⟩:=v.split
    refine ⟨u.left.mul v.left,u.right.mul v.right,r*y.1+x.2*s,
      (k.mul v.left).add (u.right.mul l),?_⟩
    change x.1*y.1-x.2*y.2=e*(r*y.1+x.2*s)
    linear_combination y.1*h+x.2*j

lemma fixed {x : ℝ} {v : F} (h : Red A x v) : Diff A e (x,x) (Tangent.hold v) :=
  ⟨h,h,0,Red.zero,by change x-x=e*0;ring⟩

lemma moving {x y : ℝ} {v : F} (h : Red A x v) (j : Red A y v) :
    Diff A (x-y) (x,y) (Tangent.vary v) :=
  ⟨h,j,1,Red.one,(mul_one _).symm⟩

end

end LineFold
