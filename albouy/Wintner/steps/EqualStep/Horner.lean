module

public import EqualStep.Arith

@[expose] public section
namespace EqualStep.Pack
open Finset

/-! Integer polynomial witnesses. Coefficients run from low to high powers,
first in the inside variable and then in the outside variable. -/
abbrev Seq := List ℤ
abbrev Grid := List Seq

noncomputable def monoEval (t : ℝ) : Seq→ℝ
  | [] => 0
  | a::v => (a:ℝ)+t*monoEval t v

noncomputable def eval (m t : ℝ) : Grid→ℝ
  | [] => 0
  | v::g => monoEval t v+m*eval m t g

def lin (s : Site) (t : Wire) : Seq→Wire
  | [] => constant s 0
  | a::v => total (constant s a) (times s t (lin s t v))

def mat (s : Site) (m t : Wire) : Grid→Wire
  | [] => constant s 0
  | v::g => total (lin s t v) (times s m (mat s m t g))

variable {s : Site} {X : List ℝ} {x y : Wire} {r t : ℝ}

lemma Sound.lin (p : Sound s X y t) (f : Seq) :
    Sound s X (Pack.lin s y f) (monoEval t f) := by
  induction f with
  | nil => exact Sound.zero s X
  | cons k f h => exact (const s X k).add (p.multiply h)

lemma Sound.mat (p : Sound s X x r) (q : Sound s X y t) (g : Grid) :
    Sound s X (Pack.mat s x y g) (eval r t g) := by
  induction g with
  | nil => exact Sound.zero s X
  | cons v g h => exact (q.lin v).add (p.multiply h)

structure Ratio where
  num : Grid
  den : ℕ

noncomputable def val (z : Ratio) (m t : ℝ) : ℝ := eval m t z.num/z.den

def mapQ (s : Site) (m t : Wire) (z : Ratio) :=
  mulQ s 1 z.den (mat s m t z.num)

lemma Sound.mapQ (p : Sound s X x r) (q : Sound s X y t) (z : Ratio) :
    Sound s X (Pack.mapQ s x y z) (val z r t) := by
  refine ((p.mat q z.num).fraction 1 z.den).congr ?_
  rw [val,Int.cast_one,one_div,mul_comm,div_eq_mul_inv]

def power (s : Site) (x : Wire) : ℕ→Wire := powW s x

lemma Sound.power (p : Sound s X x r) (k : ℕ) :
    Sound s X (Pack.power s x k) (r^k) := p.pow k

end EqualStep.Pack
