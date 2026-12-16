module

public import ThreeBody.SpaceRarityOptSite

/-! # Evaluating a polynomial on a point or a rectangle -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Opt
open Rarity.Arc

/-- The first three variations and three quadratic coefficients.
The last three slots use one entry for the mixed monomial. -/
structure Jet (S : Type) where
  val : S
  dr : S
  dx : S
  dy : S
  xx : S
  xy : S
  yy : S

namespace Jet
variable {S : Type}

def plus [Add S] (a b : Jet S) : Jet S :=
  ⟨a.val+b.val,a.dr+b.dr,a.dx+b.dx,a.dy+b.dy,
    a.xx+b.xx,a.xy+b.xy,a.yy+b.yy⟩

def minus [Sub S] (a b : Jet S) : Jet S :=
  ⟨a.val-b.val,a.dr-b.dr,a.dx-b.dx,a.dy-b.dy,
    a.xx-b.xx,a.xy-b.xy,a.yy-b.yy⟩

def neg [Neg S] (a : Jet S) : Jet S :=
  ⟨-a.val,-a.dr,-a.dx,-a.dy,-a.xx,-a.xy,-a.yy⟩

def times [Add S] [Mul S] (a b : Jet S) : Jet S :=
  ⟨a.val*b.val,a.dr*b.val+a.val*b.dr,a.dx*b.val+a.val*b.dx,a.dy*b.val+a.val*b.dy,
    a.xx*b.val+a.val*b.xx+a.dx*b.dx,a.xy*b.val+a.val*b.xy+a.dx*b.dy+a.dy*b.dx,
    a.yy*b.val+a.val*b.yy+a.dy*b.dy⟩

def eval [Add S] [Sub S] [Neg S] [Mul S] (c : ℕ → S) (r w t d : S) : Expr → Jet S
  | .mean => ⟨r,c 1,c 0,c 0,c 0,c 0,c 0⟩
  | .share => ⟨w,c 0,c 0,c 0,c 0,c 0,c 0⟩
  | .time => ⟨t,c 0,c 1,c 0,c 0,c 0,c 0⟩
  | .angle => ⟨d,c 0,c 0,c 1,c 0,c 0,c 0⟩
  | .num i => ⟨c i,c 0,c 0,c 0,c 0,c 0,c 0⟩
  | .add f g => (eval c r w t d f).plus (eval c r w t d g)
  | .sub f g => (eval c r w t d f).minus (eval c r w t d g)
  | .neg f => (eval c r w t d f).neg
  | .mul f g => (eval c r w t d f).times (eval c r w t d g)

def ball (r w t d : Hull) (e : Expr) := eval Hull.point r w t d e

def rational (r w t d : ℚ) (e : Expr) := eval Nat.cast r w t d e

noncomputable def real (r w t d : ℝ) (e : Expr) := eval Nat.cast r w t d e

lemma val_real (r w t d : ℝ) (e : Expr) : (real r w t d e).val=e.scalar r w t d := by
  unfold real
  induction e <;> simp_all only [eval,Expr.scalar,plus,minus,neg,times]

end Jet

end Opt

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
