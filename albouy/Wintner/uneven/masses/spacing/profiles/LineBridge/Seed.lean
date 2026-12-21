module

public import LineBridge.Observations

@[expose] public section
noncomputable section
namespace LineBridge
open scoped Matrix Classical

open Four LinePencil LineSign
open LineSign.Pencil (atPoint)
variable {U V : ℝ}

open LineJet LineJet.Expr
variable {a p w s c : ℝ}

/-- The common force functional, before choosing a clock and an exceptional shear. -/
def data (U V a p w s c : ℝ) : LineJet.Data :=
  ⟨a,p,s,c,w,atPoint U V Pencil.l,see U V⟩

lemma seed (g : Site U V) {x y : Expr} (u : Pure (code U V a p w) x s)
    (v : Pure (code U V a p w) y c) :
    Seeds (code U V a p w) (Pattern.problem x y) (data U V a p w s c) :=
  ⟨key5 _ _ _ _ _,key7 _ _ _ _ _,u,v,key11 _ _ _ _ _,key13 _ _ _ _ _,known g⟩

def exceptional (s c : ℝ) : Prop :=
  s=0 ∧ c=1 ∨ s=1 ∧ c=4 ∨ s=1 ∧ c=4/3

lemma alternatives (g : Site U V) (h : exceptional s c) :
    Seeds (code U V a p w) Pattern.level (data U V a p w s c) ∨
    Seeds (code U V a p w) Pattern.half (data U V a p w s c) ∨
    Seeds (code U V a p w) Pattern.high (data U V a p w s c) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl (seed (x:=0) (y:=1) g (by intro r d;rw [eval_nat,Nat.cast_zero])
      (by intro r d;rw [eval_nat,Nat.cast_one]))
  · exact .inr (.inl (seed (x:=1) (y:=4) g (by intro r d;rw [eval_nat,Nat.cast_one])
      (by intro r d;rw [eval_nat];norm_num)))
  exact .inr (.inr (seed (x:=1) (y:=rat 4 3) g (by intro r d;rw [eval_nat,Nat.cast_one])
    (by intro r d;rw [eval_rat];norm_num)))

theorem impossible (g : Site U V) (h : exceptional s c)
    (ha : a≠0) (hw : 0≤w)
    (f : 0<atPoint U V Pencil.flat)
    (z : ∀ r,0<Pencil.quadratic U V r ∨ Pencil.cubic U V r<0)
    {x : Positions} (law : Law (data U V a p w s c) x) : False :=
  LineJet.contradiction (alternatives g h) law ha hw (values g) f z

end LineBridge
