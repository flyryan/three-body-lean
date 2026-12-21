module

public import LineJet.Finish
public import LineJet.Small

@[expose] public section
noncomputable section
namespace LineJet
open scoped Matrix Classical

open Expr Pattern
variable {E : Env} {p : Plan} {s : Data} {x : Positions}
  {n : ℕ} {y : Expr}

lemma has_zero (h : Seeds E p s) (w : Law s x) (t : checked p n y=true) :
    val (edge E 0 0) y=0 := by
  obtain ⟨a,b⟩:=Bool.and_eq_true _ _ |>.mp t
  rw [←eq_of_test _ _ _ b]
  exact vanishes h w a 0 0

lemma atom5 (E : Env) (r d : ℝ) :
    val (edge E r d) (atom 5)=E 5 := by
  rw [eval_atom, read_prime _ (show Nat.Prime 5 by decide)]
  simp [edge]

lemma atom7 (E : Env) (r d : ℝ) :
    val (edge E r d) (atom 7)=E 7 := by
  rw [eval_atom, read_prime _ (show Nat.Prime 7 by decide)]
  simp [edge]

lemma atom11 (E : Env) (r d : ℝ) :
    val (edge E r d) (atom 11)=E 11 := by
  rw [eval_atom, read_prime _ (show Nat.Prime 11 by decide)]
  simp [edge]

lemma atom13 (E : Env) (r d : ℝ) :
    val (edge E r d) (atom 13)=E 13 := by
  rw [eval_atom, read_prime _ (show Nat.Prime 13 by decide)]
  simp [edge]

lemma atom17 (E : Env) (r d : ℝ) :
    val (edge E r d) (atom 17)=E 17 := by
  rw [eval_atom, read_prime _ (show Nat.Prime 17 by decide)]
  simp [edge]

lemma atom19 (E : Env) (r d : ℝ) :
    val (edge E r d) (atom 19)=E 19 := by
  rw [eval_atom, read_prime _ (show Nat.Prime 19 by decide)]
  simp [edge]

lemma atom23 (E : Env) (r d : ℝ) :
    val (edge E r d) (atom 23)=E 23 := by
  rw [eval_atom, read_prime _ (show Nat.Prime 23 by decide)]
  simp [edge]

lemma atom29 (E : Env) (r d : ℝ) :
    val (edge E r d) (atom 29)=E 29 := by
  rw [eval_atom, read_prime _ (show Nat.Prime 29 by decide)]
  simp [edge]

lemma atom31 (E : Env) (r d : ℝ) :
    val (edge E r d) (atom 31)=E 31 := by
  rw [eval_atom, read_prime _ (show Nat.Prime 31 by decide)]
  simp [edge]

lemma atom37 (E : Env) (r d : ℝ) :
    val (edge E r d) (atom 37)=E 37 := by
  rw [eval_atom, read_prime _ (show Nat.Prime 37 by decide)]
  simp [edge]

lemma atom41 (E : Env) (r d : ℝ) :
    val (edge E r d) (atom 41)=E 41 := by
  rw [eval_atom, read_prime _ (show Nat.Prime 41 by decide)]
  simp [edge]

lemma atom43 (E : Env) (r d : ℝ) :
    val (edge E r d) (atom 43)=E 43 := by
  rw [eval_atom, read_prime _ (show Nat.Prime 43 by decide)]
  simp [edge]

lemma atom47 (E : Env) (r d : ℝ) :
    val (edge E r d) (atom 47)=E 47 := by
  rw [eval_atom, read_prime _ (show Nat.Prime 47 by decide)]
  simp [edge]

lemma atom53 (E : Env) (r d : ℝ) :
    val (edge E r d) (atom 53)=E 53 := by
  rw [eval_atom, read_prime _ (show Nat.Prime 53 by decide)]
  simp [edge]

lemma atom59 (E : Env) (r d : ℝ) :
    val (edge E r d) (atom 59)=E 59 := by
  rw [eval_atom, read_prime _ (show Nat.Prime 59 by decide)]
  simp [edge]

lemma atom61 (E : Env) (r d : ℝ) :
    val (edge E r d) (atom 61)=E 61 := by
  rw [eval_atom, read_prime _ (show Nat.Prime 61 by decide)]
  simp [edge]

lemma atom67 (E : Env) (r d : ℝ) :
    val (edge E r d) (atom 67)=E 67 := by
  rw [eval_atom, read_prime _ (show Nat.Prime 67 by decide)]
  simp [edge]

lemma atom71 (E : Env) (r d : ℝ) :
    val (edge E r d) (atom 71)=E 71 := by
  rw [eval_atom, read_prime _ (show Nat.Prime 71 by decide)]
  simp [edge]

lemma atom73 (E : Env) (r d : ℝ) :
    val (edge E r d) (atom 73)=E 73 := by
  rw [eval_atom, read_prime _ (show Nat.Prime 73 by decide)]
  simp [edge]

lemma atom79 (E : Env) (r d : ℝ) :
    val (edge E r d) (atom 79)=E 79 := by
  rw [eval_atom, read_prime _ (show Nat.Prime 79 by decide)]
  simp [edge]

lemma atom83 (E : Env) (r d : ℝ) :
    val (edge E r d) (atom 83)=E 83 := by
  rw [eval_atom, read_prime _ (show Nat.Prime 83 by decide)]
  simp [edge]

lemma atom89 (E : Env) (r d : ℝ) :
    val (edge E r d) (atom 89)=E 89 := by
  rw [eval_atom, read_prime _ (show Nat.Prime 89 by decide)]
  simp [edge]

lemma atom97 (E : Env) (r d : ℝ) :
    val (edge E r d) (atom 97)=E 97 := by
  rw [eval_atom, read_prime _ (show Nat.Prime 97 by decide)]
  simp [edge]

lemma atom101 (E : Env) (r d : ℝ) :
    val (edge E r d) (atom 101)=E 101 := by
  rw [eval_atom, read_prime _ (show Nat.Prime 101 by decide)]
  simp [edge]

lemma atom103 (E : Env) (r d : ℝ) :
    val (edge E r d) (atom 103)=E 103 := by
  rw [eval_atom, read_prime _ (show Nat.Prime 103 by decide)]
  simp [edge]

lemma atom107 (E : Env) (r d : ℝ) :
    val (edge E r d) (atom 107)=E 107 := by
  rw [eval_atom, read_prime _ (show Nat.Prime 107 by decide)]
  simp [edge]

lemma atom109 (E : Env) (r d : ℝ) :
    val (edge E r d) (atom 109)=E 109 := by
  rw [eval_atom, read_prime _ (show Nat.Prime 109 by decide)]
  simp [edge]

lemma atom113 (E : Env) (r d : ℝ) :
    val (edge E r d) (atom 113)=E 113 := by
  rw [eval_atom, read_prime _ (show Nat.Prime 113 by decide)]
  simp [edge]

theorem no_half (h : Seeds E half s) (w : Law s x) (a : E 5≠0) : False := by
  have t:=has_zero h w half_six
  simp only [six,eval_mul,eval_rat,atom5] at t
  exact (mul_ne_zero (by norm_num) a) t

end LineJet
