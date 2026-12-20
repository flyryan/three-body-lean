module

public import EqualStep.Attract
public import Chords.Barycenter

@[expose] public section
noncomputable section
namespace EqualStep
open Set Filter Topology Polynomial Horizon
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {f g h q v : ℝ → ℝ} {u w a c d b : ℝ} {n i k : ℕ} {s p r : ps}
variable {ν t : ℝ}

open Tilt Four Strait Beam
variable {m : Label→ℝ} {o i j : Label} {x y z : V ℝ}
  {q v : ℝ→Row Label ℝ} {u b : Row Label ℝ} {I : Set ℝ}
  {α β γ σ ρ δ c r t p : ℝ}

variable {s A ℓ a : ℝ} {P L N : Label→ps} {J : Label→Label→ps}


def flip : Equiv.Perm Four.Label := Fin.revPerm

lemma reflect (i : Four.Label) : idx (flip i)+idx i=3 := by
  fin_cases i <;> norm_num [idx,flip,Fin.revPerm,Fin.rev]

def Echoes (X : Row Four.Label ℝ) : Prop :=
  X 3-X 0=(X 1-X 0)+(X 2-X 0)

lemma Echoes.sum (e : Echoes u) (i : Four.Label) : u (flip i)+u i=u 3+u 0 := by
  have h : u 1+u 2=u 3+u 0 := by
    calc
      _ = ((u 1-u 0)+(u 2-u 0))+u 0+u 0 := by abel
      _ = _ := by rw [←show u 3-u 0=_ from e];abel
  fin_cases i
  · rfl
  · exact (add_comm _ _).trans h
  · exact h
  · exact add_comm _ _

lemma Echoes.link (e : Echoes u) : Linked flip 0 false u := by
  intro i j
  simp only [move,Bool.false_eq_true,ite_false,mirror,dotProduct_zero,smul_zero,sub_zero]
  have f:=eq_sub_of_add_eq (e.sum i)
  have g:=eq_sub_of_add_eq (e.sum j)
  rw [f,g]
  abel

lemma echoes_of_link (h : Linked flip 0 false u) : Echoes u := by
  have d:=h 3 1
  simp only [move,Bool.false_eq_true,ite_false,mirror,dotProduct_zero,smul_zero,sub_zero] at d
  change u 3-u 1= -(u 0-u 2) at d
  unfold Echoes
  rw [←sub_add_sub_cancel (u 3) (u 1) (u 0),d]
  abel

lemma Spaced.echoes (d : Spaced u) : Echoes u := by
  unfold Echoes
  rw [d 3,d 2]
  rw [show idx 3=(1:ℝ)+idx 2 by norm_num [idx],add_smul,one_smul]

lemma offset_pair (g : Ortho x y z)
    (p : axis b 0 x 3=axis b 0 x 1+axis b 0 x 2)
    (a : axis b 0 y 3=axis b 0 y 1+axis b 0 y 2)
    (c : axis b 0 z 3=axis b 0 z 1+axis b 0 z 2) : Echoes b := by
  unfold Echoes
  unfold axis at p a c
  rw [g.resolve (b 3-b 0),p,a,c]
  conv_rhs => rw [g.resolve (b 1-b 0),g.resolve (b 2-b 0)]
  simp only [add_smul]
  abel

end EqualStep
