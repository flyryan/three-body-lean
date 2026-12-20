module

public import EqualStep.InitialRows

@[expose] public section
namespace EqualStep.Pack
open Finset

open Four
local notation "ps" => PowerSeries ℝ
variable {s : Site} {X : List ℝ} {d : Data}
  {r a β δ t p w : ℝ} {P L N : Label→ps} {J : Label→Label→ps}

noncomputable def top (t : ℝ) := 137*t-189
noncomputable def bottom (t : ℝ) := (t-2)*(85*t-33)

lemma excluded (h : 0<r) (e : ¬(r=1 ∧ t=1)) (z : cutP t r=0) :
    t≠0 ∧ t-1≠0 ∧ 2*t-3≠0 ∧ bottom t≠0 := by
  unfold cutP at z
  refine ⟨?_,?_,?_,?_⟩
  · intro l
    rw [l] at z
    linarith
  · intro l
    rw [sub_eq_zero.mp l] at z
    exact e ⟨by linarith,sub_eq_zero.mp l⟩
  · intro l
    rw [show t=3/2 by linarith] at z
    linarith
  · intro l
    unfold bottom at l
    rcases mul_eq_zero.mp l with k|k
    · rw [sub_eq_zero.mp k] at z
      norm_num at z
    · rw [show t=33/85 by linarith] at z
      norm_num at z

lemma distinct (h : 0<r) (e : ¬(r=1 ∧ t=1)) (z : cutP t r=0) : cutJ t r≠0 := by
  obtain ⟨u,v,c,d⟩:=excluded h e z
  intro j
  have ne : t-2≠0 := left_ne_zero_of_mul d
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero u ne) v) c
  unfold cutP at z
  unfold cutJ at j
  linear_combination
    ((t-2)*(85*t-33)*j - (t*(t*(4025*t-6466)-6237)+6138)*z)/475080

lemma choose (k : Script r a β 1 t p w J P L N) (b : a≠0) (h : 0<r) (e : ¬(r=1 ∧ t=1)) :
    (β=0 ∧ cutP t r≠0 ∧ 84*p*cutP t r= -cutJ t r) ∨
    ((β=1/2 ∨ β= -1/2) ∧ cutP t r=0) := by
  obtain ⟨z,j⟩:=equations k b
  by_cases g : cutP t r=0
  · have w:=distinct h e g
    refine .inr ⟨?_,g⟩
    rw [g,zero_mul] at j
    have f:= (mul_eq_zero.mp ((mul_eq_zero.mp j).resolve_left (by norm_num))).resolve_right w
    have u : (β-1/2)*(β+1/2)=0 := by linear_combination f/4
    rcases mul_eq_zero.mp u with h|h
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  have x := (mul_eq_zero.mp z).resolve_right g
  exact .inl ⟨x,g,by rw [x] at j;linear_combination -j/3⟩

end EqualStep.Pack
