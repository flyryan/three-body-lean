module

public import EqualStep.Make
public import EqualStep.Program

@[expose] public section
namespace EqualStep.Pack
open Finset

open Four Tilt
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {s : Site} {X : List ℝ} {x y z : Wire} {d : Data}
  {r a β δ t p w : ℝ} {P L N : Label→ps} {J : Label→Label→ps}
  {n m k : ℕ} {i j : Label} {f g : Jet} {b c : ps} {q : Rows}

lemma four_sum (f : Label→ℝ) : (∑ i, f i)=f 0+f 1+(f 2+f 3) := by
  norm_num [Four.Label,Fin.sum_univ_succ]
  ring

lemma all_four {f : Key→Wire} {g : Label→ℝ} (p : ∀ j, Sound s X (f j) (g j)) :
    Sound s X (over f) (∑ j, g j) := by
  rw [four_sum]
  exact ((p 0).add (p 1)).add ((p 2).add (p 3))

def Edges (s : Site) (X : List ℝ) (n : ℕ) (h : Links) (J : Label→Label→ps) :=
  ∀ i j, i≠j → Agrees s X n (h i j) (J i j)

variable {h : Links} {x : Field} {B U : Label→ℝ}

lemma force_ok (g : Given s X d r a β δ t p w) (l : Edges s X n h J)
    (u : Column s X n x P) (i : Label) :
    Sound s X (fieldAt s d h x n i) (cf n (pull (wt a r) J P i)) := by
  rw [pull,map_sum]
  apply all_four
  intro j
  by_cases e : i=j
  · subst j
    simp only [↓reduceIte,sub_self,mul_zero,map_zero]
    exact Sound.zero _ _
  rw [ite_eq_right e,mul_assoc,PowerSeries.coeff_C_mul]
  exact (g.mass_ok j).multiply (((l i j e).product ((u j).difference (u i))) n le_rfl)

lemma emitted (g : Given s X d r a β δ t p w) (l : Edges s X n h J)
    (u : Column s X n x P) (b : Table (wt a r) 0 (a*radial r) J U B P) (dₙ : 0<n) :
    Column s X (n+1) (update s d h n x) P := by
  intro i
  apply (u i).more
  have k:=((g.gravity.scaleBy (2-((n:ℤ)-1)*n)).multiply (u i n le_rfl))
  have m:=((force_ok g l u i).diff (force_ok g l u 0)).add k
  refine (m.fraction 1 (n*(n+1))).congr ?_
  have y := b.impulse i n dₙ
  rw [map_sub] at y
  push_cast
  field_simp
  linear_combination -y

theorem Given.run_ok (g : Given s X d r a β δ t p w) (k : Script r a β δ t p w J P L N)
    (n : ℕ) : MatrixAt s X (n+1) (run s d n) P L N := by
  induction n with
  | zero => exact g.seed k
  | succ n ih =>
    have l : Edges s X (n+1) (links s d (run s d n) (n+1)) J :=
      fun _ _ => ih.links_ok k g
    exact ⟨emitted g l ih.fst k.first (Nat.succ_pos n),
      emitted g l ih.snd k.second (Nat.succ_pos n),
      emitted g l ih.thd k.third (Nat.succ_pos n)⟩

end EqualStep.Pack
