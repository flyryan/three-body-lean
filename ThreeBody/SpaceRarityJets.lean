module

public import ThreeBody.SpaceRarityCalculus

/-! # Second logarithmic derivatives of polynomial expressions -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc

/-- A scalar and its first two derivatives with respect to log t. -/
structure Row (S : Type) where
  val : S
  speed : S
  change : S

namespace Row
variable {S : Type}

def add [Add S] (x y : Row S) : Row S :=
  ⟨x.val+y.val,x.speed+y.speed,x.change+y.change⟩
def sub [Sub S] (x y : Row S) : Row S :=
  ⟨x.val-y.val,x.speed-y.speed,x.change-y.change⟩
def neg [Neg S] (x : Row S) : Row S :=
  ⟨-x.val,-x.speed,-x.change⟩
def mul [Add S] [Mul S] (two : S) (x y : Row S) : Row S :=
  ⟨x.val*y.val,x.val*y.speed+x.speed*y.val,
    x.val*y.change+two*x.speed*y.speed+x.change*y.val⟩

end Row

/-- Four input slots, for the mean, share, parameter and scaled parameter. -/
inductive Expr where
  | mean
  | share
  | time
  | angle
  | num (i : ℕ)
  | add (x y : Expr)
  | sub (x y : Expr)
  | neg (x : Expr)
  | mul (x y : Expr)

namespace Expr
instance {i : ℕ} : OfNat Expr i := ⟨num i⟩
instance : Add Expr := ⟨add⟩
instance : Sub Expr := ⟨sub⟩
instance : Neg Expr := ⟨neg⟩
instance : Mul Expr := ⟨mul⟩

def run {S : Type} [Add S] [Sub S] [Neg S] [Mul S]
    (ofNat : ℕ → S) (a n t d : Row S) : Expr → Row S
  | .mean => a
  | .share => n
  | .time => t
  | .angle => d
  | .num i => ⟨ofNat i,ofNat 0,ofNat 0⟩
  | .add x y => (run ofNat a n t d x).add (run ofNat a n t d y)
  | .sub x y => (run ofNat a n t d x).sub (run ofNat a n t d y)
  | .neg x => (run ofNat a n t d x).neg
  | .mul x y => (run ofNat a n t d x).mul (ofNat 2) (run ofNat a n t d y)

end Expr

noncomputable def moving (k t : ℝ) (e : Expr) : Row ℝ :=
  Expr.run (fun i => (i:ℝ))
    ⟨axis k t,(velocity k t).u,(acceleration k t).u⟩
    ⟨mate k t,(velocity k t).v,(acceleration k t).v⟩ ⟨t,t,t⟩ ⟨k*t,k*t,k*t⟩ e

lemma moving_time (k t : ℝ) : moving k t .time = ⟨t,t,t⟩ := rfl

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
