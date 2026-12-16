module

public import ThreeBody.SpaceSturmRule

/-! # Signed queries on retained subsets -/
@[expose] public section
open Set Filter Polynomial SignType
open scoped Topology
namespace ThreeBody.Space.RootSigns

variable {p : Row}

/-- One rational test expression together with its required sign. -/
structure Gate (p : Row) where
  rule : Rule
  value : Residue p

def Gate.holds (g : Gate p) (x : ℝ) : Prop := g.rule.test (g.value.read x)

open Residue
abbrev Ask (p : Row) := Residue p → ℤ

/-- Ignore weights that cancel out of the selected sign formula. -/
def cut (q : Ask p) (g : Gate p) : Ask p := fun z =>
  let u := z*g.value
  match g.rule with
  | .positive => (q u+q (u*g.value))/2
  | .nonnegative => (2*q z+q u-q (u*g.value))/2
  | .vanish => q z-q (u*g.value)

lemma cut_eq (q : Ask p) (g : Gate p) (z : Residue p) :
    cut q g z = g.rule.twice (q z) (q (z*g.value)) (q (z*g.value*g.value)) / 2 := by
  rcases g with ⟨r,y⟩
  cases r <;> simp only [cut,Rule.twice,Int.mul_ediv_cancel_left _ (by decide : (2:ℤ)≠0)]

/-- The query counts signs on a subset of the original real roots. -/
def Correct (q : Ask p) (S : Finset ℝ) : Prop :=
  ∀ z, q z = ∑ x ∈ S, (sign (read x z) : ℤ)

lemma Correct.one {q : Ask p} {S : Finset ℝ} (h : Correct q S) :
    q 1=(S.card : ℤ) := by
  rw [h]
  simp [read_one]

lemma Correct.cut_ok {q : Ask p} {S : Finset ℝ} (h : Correct q S) (hs : S⊆Row.zeros p)
    (g : Gate p) [DecidablePred g.holds] :
    Correct (cut q g) (S.filter g.holds) := by
  intro z
  rw [cut_eq,h,h,h]
  have h₁ := Finset.sum_congr (s₁:=S) rfl fun x hx =>
    congrArg (fun w : ℝ => (sign w : ℤ)) (read_mul (hs hx) z g.value)
  have h₂ := Finset.sum_congr (s₁:=S) rfl fun x hx =>
    congrArg (fun w : ℝ => (sign w : ℤ))
      (show read x (z*g.value*g.value) = read x z*read x g.value*read x g.value by
        rw [read_mul (hs hx),read_mul (hs hx)])
  rw [h₁,h₂]
  exact @Rule.combine g.rule S (fun x => read x z) (fun x => read x g.value)
    (show DecidablePred g.holds from inferInstance)

end ThreeBody.Space.RootSigns
