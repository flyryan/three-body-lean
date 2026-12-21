module

public import LineMarks.Minor

@[expose] public section
namespace LineMarks
noncomputable section
open LineRadial LineVary LineBuild LineGrain LineScale LineDigits Finset
variable {K : Type} [Field K] [CharZero K]
variable {I : Type} [Fintype I] {d : Table I K} {p : Params K}

open Polynomial

def column (d : Table I K) (r : K) (j : ℕ) :=
  pole (screen d (7+2*j)) r

theorem vertical (i : I) (h : Data p d) (v : Outer p) (a : p.a=0)
    (l : p.d=0) (r : K) : ∃ j : ℕ,j≤3 ∧ column d r j ≠ 0 := by
  by_contra! none
  have eq (j : ℕ) (t : j≤3) :
      (atZero d (7+2*j)).coeff j +
        multiplier K (j+2) 2 * (r*evenMoment d 2)=0 := by
    have z := (edge h r j).2
    rw [show pole (screen d (7+2*j)) r = 0 from none j t,coeff_zero] at z
    exact z.symm
  have u : (atZero d 7).coeff 0 + multiplier K 2 2 * (r*evenMoment d 2)=0 :=
    eq 0 (by decide)
  have w : (atZero d 9).coeff 1 + multiplier K 3 2 * (r*evenMoment d 2)=0 :=
    eq 1 (by decide)
  have x : (atZero d 11).coeff 2 + multiplier K 4 2 * (r*evenMoment d 2)=0 :=
    eq 2 (by decide)
  have y : (atZero d 13).coeff 3 + multiplier K 5 2 * (r*evenMoment d 2)=0 :=
    eq 3 (by decide)
  rw [seven i h a l] at u
  rw [(ninth i h a l).2] at w
  rw [term11 i h a l] at x
  rw [term13 i h a l] at y
  exact vertical_minor v u w x y

theorem three (i : I) (h : Data p d) (v : Outer p)
    (a : p.a=0) (l : p.d=0) (r : K) :
    ∃ s : Finset K,s.card≤3 ∧ ∀ w,Accepts d r w → w∈s := by
  obtain ⟨j,c,t⟩:=vertical i h v a l r
  obtain ⟨s,c,o⟩:=cap_roots t (((edge h r j).1).trans c)
  exact ⟨s,c,fun w e=>o w (e _ (by omega : 6≤7+2*j) (by omega))⟩

#print axioms three

end

end LineMarks
