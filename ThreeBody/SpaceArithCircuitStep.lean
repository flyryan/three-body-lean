module

public import ThreeBody.SpaceArithCircuitConvolution

/-! # Constants, external coordinates and operations at a chosen order -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Arithmetic

namespace Circuit

open Polynomial
variable {α : Type} {A : Ops α} {Rel : α → ℝ → Prop}
  {P : Params α} {M : Masses} {e δ : ℝ} {x : Sphere} {v : Coord → α}
  {n m i j k : ℕ}

lemma param_spec (hp : Represents Rel P M e δ) (i : Fin 8) :
    Rel (paramAt P i) (paramAt (realParams M e δ) i) := by
  fin_cases i
  · exact hp.inv₁
  · exact hp.inv₂
  · exact hp.inv₃
  · exact hp.c₁
  · exact hp.c₂
  · exact hp.c₃
  · exact hp.energy
  · exact hp.delta

lemma param_formal (M : Masses) (e δ : ℝ) (i : Fin 8) :
    paramAt (formalParams M e δ) i = C (paramAt (realParams M e δ) i) := by
  fin_cases i <;> rfl

def constant (A : Ops α) (n : ℕ) (a : α) : α :=
  if n = 0 then a else A.literal 0

lemma constant_spec (H : Models A Rel) {a : α} {b : ℝ} (ha : Rel a b) (n : ℕ) :
    Rel (constant A n a) ((C b).coeff n) := by
  rw [constant,coeff_C]
  split
  · exact ha
  exact H.zero

def Atom.step (A : Ops α) (P : Params α) (v : Coord → α) (n : ℕ) : Atom → α
  | .lit q => constant A n (A.literal q)
  | .param i => constant A n (paramAt P i)
  | .coord i => v i

variable {u : ℕ → Sphere} {h : History α} {w : Array ℝ[X]}

lemma Atom.step_spec (H : Models A Rel) (hp : Represents Rel P M e δ)
    (hv : Tracks Rel v (u n)) (hn : n ≤ m) (a : Atom) :
    Rel (a.step A P v n) ((a.eval formalOps (formalParams M e δ) (realPrefix u m)).coeff n) := by
  cases a with
  | lit q => exact constant_spec H (H.literal q) n
  | param i =>
    rw [Atom.eval,param_formal]
    exact constant_spec H (param_spec hp i) n
  | coord i =>
    rw [Atom.eval,realPrefix_coeff _ _ _ hn]
    exact hv i

def Instruction.step (A : Ops α) (P : Params α) (v : Coord → α) (n : ℕ) (h : History α) :
    Instruction → α
  | .atom a => a.step A P v n
  | .bin o i j => o.step A h i j n

lemma Instruction.step_spec (H : Models A Rel) (hp : Represents Rel P M e δ)
    (hv : Tracks Rel v (u n)) (hn : n ≤ m)
    (hc : Covers A Rel (n+1) h w) (hs : h.size = w.size) (a : Instruction) :
    Rel (a.step A P v n h)
      ((a.value formalOps (formalParams M e δ) (realPrefix u m) w).coeff n) := by
  cases a with
  | atom a => exact a.step_spec H hp hv hn
  | bin o i j => exact o.step_spec H hc hs i j

end Circuit

end Arithmetic

end ThreeBody.Space
