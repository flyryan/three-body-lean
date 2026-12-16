module

public import ThreeBody.SpaceRarityOptPoly

/-! # Homogeneous evaluation of the existing four-variable expressions -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace TestZero
open Rarity.Arc

/-- An evaluator needs only whole numbers and these four operations.
No division occurs even for a non-monic defining polynomial. -/
structure Mode (A : Type) where
  lit : ℕ → A
  neg : A → A
  add : A → A → A
  sub : A → A → A
  mul : A → A → A

/-- Degree in the three coordinates given with a common denominator. -/
def grade : Expr → ℕ
  | .mean | .num _ => 0
  | .share | .angle | .time => 1
  | .neg a => grade a
  | .add a b | .sub a b => max (grade a) (grade b)
  | .mul a b => grade a + grade b

variable {A B : Type}

namespace Mode
variable (m : Mode A)

def extend (h a : A) : ℕ → A
  | 0 => a
  | n+1 => m.mul h (extend h a n)

def form (r w t d h : A) : Expr → A
  | .mean => r
  | .share => w
  | .time => t
  | .angle => d
  | .num i => m.lit i
  | .neg f => m.neg (form r w t d h f)
  | .add f g => m.add (m.extend h (form r w t d h f) (grade g-grade f))
      (m.extend h (form r w t d h g) (grade f-grade g))
  | .sub f g => m.sub (m.extend h (form r w t d h f) (grade g-grade f))
      (m.extend h (form r w t d h g) (grade f-grade g))
  | .mul f g => m.mul (form r w t d h f) (form r w t d h g)

end Mode

structure Tracks (a : Mode A) (b : Mode B) (R : A → B → Prop) : Prop where
  lit : ∀ i, R (a.lit i) (b.lit i)
  neg : ∀ {x y}, R x y → R (a.neg x) (b.neg y)
  add : ∀ {x y z w}, R x y → R z w → R (a.add x z) (b.add y w)
  sub : ∀ {x y z w}, R x y → R z w → R (a.sub x z) (b.sub y w)
  mul : ∀ {x y z w}, R x y → R z w → R (a.mul x z) (b.mul y w)

namespace Tracks
variable {a : Mode A} {b : Mode B} {R : A → B → Prop}
  {r w t d h x : A} {r' w' t' d' h' x' : B}

lemma extend (m : Tracks a b R) (hh : R h h') (hx : R x x') (n : ℕ) :
    R (a.extend h x n) (b.extend h' x' n) := by
  induction n with
  | zero => exact hx
  | succ n ih => exact m.mul hh ih

theorem follow (m : Tracks a b R) (hr : R r r') (hw : R w w') (ht : R t t')
    (hd : R d d') (hh : R h h') (e : Expr) :
    R (a.form r w t d h e) (b.form r' w' t' d' h' e) := by
  induction e with
  | mean => exact hr
  | share => exact hw
  | time => exact ht
  | angle => exact hd
  | num i => exact m.lit i
  | neg f hf => exact m.neg hf
  | add f g hf hg => exact m.add (m.extend hh hf (grade g-grade f)) (m.extend hh hg (grade f-grade g))
  | sub f g hf hg => exact m.sub (m.extend hh hf (grade g-grade f)) (m.extend hh hg (grade f-grade g))
  | mul f g hf hg => exact m.mul hf hg

end Tracks

def ordinary (S : Type) [Ring S] : Mode S := ⟨Nat.cast,Neg.neg,(· + ·),(· - ·),(· * ·)⟩

end TestZero

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
