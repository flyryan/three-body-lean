module

public import ThreeBody.SpatialDyadic
public import Mathlib.Computability.Halting

/-! # A primitive recursive source of dyadic intervals -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Names
open Enclosures
open Nat.Partrec (Code)
open Nat.Partrec.Code
variable {c : Code} {n k : ℕ}

/-- Before success the reported midpoint is zero. Upon first success set
it to one unit of the new precision, then double the integer at every step. -/
def update (c : Code) (p : ℕ × ℕ) :=
  if p.2 = 0 then (bif (evaln p.1 c 0).isSome then 1 else 0) else 2*p.2

def mid (c : Code) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun j a => update c (j,a)) n

lemma primitive : Primrec₂ mid := by
  refine Primrec.nat_rec (g:=update) (Primrec.const 0) ?_
  have ha : Primrec (fun p : Code × ℕ × ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
  have hb : Primrec (fun p : Code × ℕ × ℕ => (evaln p.2.1 p.1 0).isSome) :=
    Primrec.option_isSome.comp (primrec_evaln.comp
      (((Primrec.fst.comp Primrec.snd).pair Primrec.fst).pair (Primrec.const 0)))
  exact Primrec.ite (Primrec.eq.comp ha (Primrec.const 0))
    (Primrec.cond hb (Primrec.const 1) (Primrec.const 0))
    (Primrec.nat_mul.comp (Primrec.const 2) ha)

def stream (c : Code) : Enclosures.Name := fun n => ⟨mid c n,1⟩

def Stops (c : Code) (k : ℕ) : Prop := (evaln k c 0).isSome = true

def Seen (c : Code) := ∃ k, Stops c k

theorem seen_iff : Seen c ↔ (eval c 0).Dom := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hk
    exact ⟨x,evaln_sound hx⟩
  rintro ⟨x,hx⟩
  obtain ⟨k,hk⟩ := evaln_complete.mp hx
  exact ⟨k,Option.isSome_iff_exists.mpr ⟨x,hk⟩⟩

end Names

end ThreeBody.Space
