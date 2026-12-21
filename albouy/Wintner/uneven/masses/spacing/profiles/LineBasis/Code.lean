module

public import LineBasis.Reduce
public import LineSpan.Choices

@[expose] public section
noncomputable section
namespace LineBasis
open scoped Matrix Classical
open Four LineJet Beam
open LineJet.Expr LineSpan

namespace Axes
variable {A : Axes}

def code (A : Axes) : Env
  | 13 => A.rate
  | 17 => -A.sample 1 0 .second
  | 19 => -A.sample 0 1 .third
  | 23 => A.sample 2 0 .first
  | 29 => A.sample 2 0 .second
  | 31 => A.sample 1 1 .third
  | 37 => A.sample 3 0 .third
  | 41 => A.sample 4 0 .third
  | 43 => A.sample 1 0 .first
  | 47 => A.sample 5 0 .third
  | 53 => A.sample 3 0 .first
  | 59 => A.sample 3 0 .second
  | 61 => A.sample 4 0 .first
  | 67 => A.sample 4 0 .second
  | 71 => A.sample 5 0 .first
  | 73 => A.sample 5 0 .second
  | 79 => A.sample 6 0 .first
  | 83 => A.sample 6 0 .second
  | 89 => A.sample 0 1 .first
  | 97 => A.sample 0 1 .second
  | 101 => A.sample 1 1 .first
  | 103 => A.sample 1 1 .second
  | 107 => A.sample 2 1 .first
  | 109 => A.sample 2 1 .second
  | 113 => A.sample 2 1 .third
  | 127 => A.sample 6 0 .third
  | 131 => A.sample 3 1 .first
  | 137 => A.sample 3 1 .second
  | 139 => A.sample 3 1 .third
  | 149 => A.sample 4 1 .first
  | 151 => A.sample 4 1 .second
  | 157 => A.sample 4 1 .third
  | 163 => A.sample 0 2 .first
  | 167 => A.sample 0 2 .second
  | 173 => A.sample 0 2 .third
  | 179 => A.sample 1 2 .first
  | 181 => A.sample 1 2 .second
  | 191 => A.sample 1 2 .third
  | 193 => A.sample 2 2 .first
  | 197 => A.sample 2 2 .second
  | 199 => A.sample 2 2 .third
  | 211 => A.sample 0 3 .first
  | 223 => A.sample 0 3 .second
  | 227 => A.sample 0 3 .third
  | _ => 0

/-- Central configuration in the first direction, invariant span in the
second and a normalized failure of invariance of the second moment. -/
structure Fit (A : Axes) : Prop where
  mass0 : A.sample 0 0=triple (-A.rate) 0 0
  mass1 : A.sample 1 0 .third=0
  mass2 : A.sample 2 0 .third= -1

variable (A) (a p w : ℝ)
def values (A : Axes) (a p w : ℝ) := LineSpan.set A.code a p w

lemma key5 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 5)=a := by
  rw [eval_atom,read_prime _ (show Nat.Prime 5 by decide +kernel)]
  rfl

lemma key7 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 7)=p := by
  rw [eval_atom,read_prime _ (show Nat.Prime 7 by decide +kernel)]
  rfl

lemma key11 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 11)=w := by
  rw [eval_atom,read_prime _ (show Nat.Prime 11 by decide +kernel)]
  rfl

lemma key13 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 13)=A.rate := by
  rw [eval_atom,read_prime _ (show Nat.Prime 13 by decide +kernel)]
  rfl

lemma key17 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 17)=-A.sample 1 0 .second := by
  rw [eval_atom,read_prime _ (show Nat.Prime 17 by decide +kernel)]
  rfl

lemma key19 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 19)=-A.sample 0 1 .third := by
  rw [eval_atom,read_prime _ (show Nat.Prime 19 by decide +kernel)]
  rfl

lemma key23 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 23)=A.sample 2 0 .first := by
  rw [eval_atom,read_prime _ (show Nat.Prime 23 by decide +kernel)]
  rfl

lemma key29 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 29)=A.sample 2 0 .second := by
  rw [eval_atom,read_prime _ (show Nat.Prime 29 by decide +kernel)]
  rfl

lemma key31 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 31)=A.sample 1 1 .third := by
  rw [eval_atom,read_prime _ (show Nat.Prime 31 by decide +kernel)]
  rfl

lemma key37 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 37)=A.sample 3 0 .third := by
  rw [eval_atom,read_prime _ (show Nat.Prime 37 by decide +kernel)]
  rfl

lemma key41 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 41)=A.sample 4 0 .third := by
  rw [eval_atom,read_prime _ (show Nat.Prime 41 by decide +kernel)]
  rfl

lemma key43 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 43)=A.sample 1 0 .first := by
  rw [eval_atom,read_prime _ (show Nat.Prime 43 by decide +kernel)]
  rfl

lemma key47 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 47)=A.sample 5 0 .third := by
  rw [eval_atom,read_prime _ (show Nat.Prime 47 by decide +kernel)]
  rfl

lemma key53 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 53)=A.sample 3 0 .first := by
  rw [eval_atom,read_prime _ (show Nat.Prime 53 by decide +kernel)]
  rfl

lemma key59 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 59)=A.sample 3 0 .second := by
  rw [eval_atom,read_prime _ (show Nat.Prime 59 by decide +kernel)]
  rfl

lemma key61 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 61)=A.sample 4 0 .first := by
  rw [eval_atom,read_prime _ (show Nat.Prime 61 by decide +kernel)]
  rfl

lemma key67 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 67)=A.sample 4 0 .second := by
  rw [eval_atom,read_prime _ (show Nat.Prime 67 by decide +kernel)]
  rfl

lemma key71 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 71)=A.sample 5 0 .first := by
  rw [eval_atom,read_prime _ (show Nat.Prime 71 by decide +kernel)]
  rfl

lemma key73 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 73)=A.sample 5 0 .second := by
  rw [eval_atom,read_prime _ (show Nat.Prime 73 by decide +kernel)]
  rfl

lemma key79 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 79)=A.sample 6 0 .first := by
  rw [eval_atom,read_prime _ (show Nat.Prime 79 by decide +kernel)]
  rfl

lemma key83 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 83)=A.sample 6 0 .second := by
  rw [eval_atom,read_prime _ (show Nat.Prime 83 by decide +kernel)]
  rfl

lemma key89 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 89)=A.sample 0 1 .first := by
  rw [eval_atom,read_prime _ (show Nat.Prime 89 by decide +kernel)]
  rfl

lemma key97 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 97)=A.sample 0 1 .second := by
  rw [eval_atom,read_prime _ (show Nat.Prime 97 by decide +kernel)]
  rfl

lemma key101 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 101)=A.sample 1 1 .first := by
  rw [eval_atom,read_prime _ (show Nat.Prime 101 by decide +kernel)]
  rfl

lemma key103 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 103)=A.sample 1 1 .second := by
  rw [eval_atom,read_prime _ (show Nat.Prime 103 by decide +kernel)]
  rfl

lemma key107 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 107)=A.sample 2 1 .first := by
  rw [eval_atom,read_prime _ (show Nat.Prime 107 by decide +kernel)]
  rfl

lemma key109 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 109)=A.sample 2 1 .second := by
  rw [eval_atom,read_prime _ (show Nat.Prime 109 by decide +kernel)]
  rfl

lemma key113 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 113)=A.sample 2 1 .third := by
  rw [eval_atom,read_prime _ (show Nat.Prime 113 by decide +kernel)]
  rfl

lemma key127 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 127)=A.sample 6 0 .third := by
  rw [eval_atom,read_prime _ (show Nat.Prime 127 by decide +kernel)]
  rfl

lemma key131 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 131)=A.sample 3 1 .first := by
  rw [eval_atom,read_prime _ (show Nat.Prime 131 by decide +kernel)]
  rfl

lemma key137 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 137)=A.sample 3 1 .second := by
  rw [eval_atom,read_prime _ (show Nat.Prime 137 by decide +kernel)]
  rfl

lemma key139 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 139)=A.sample 3 1 .third := by
  rw [eval_atom,read_prime _ (show Nat.Prime 139 by decide +kernel)]
  rfl

lemma key149 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 149)=A.sample 4 1 .first := by
  rw [eval_atom,read_prime _ (show Nat.Prime 149 by decide +kernel)]
  rfl

lemma key151 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 151)=A.sample 4 1 .second := by
  rw [eval_atom,read_prime _ (show Nat.Prime 151 by decide +kernel)]
  rfl

lemma key157 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 157)=A.sample 4 1 .third := by
  rw [eval_atom,read_prime _ (show Nat.Prime 157 by decide +kernel)]
  rfl

lemma key163 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 163)=A.sample 0 2 .first := by
  rw [eval_atom,read_prime _ (show Nat.Prime 163 by decide +kernel)]
  rfl

lemma key167 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 167)=A.sample 0 2 .second := by
  rw [eval_atom,read_prime _ (show Nat.Prime 167 by decide +kernel)]
  rfl

lemma key173 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 173)=A.sample 0 2 .third := by
  rw [eval_atom,read_prime _ (show Nat.Prime 173 by decide +kernel)]
  rfl

lemma key179 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 179)=A.sample 1 2 .first := by
  rw [eval_atom,read_prime _ (show Nat.Prime 179 by decide +kernel)]
  rfl

lemma key181 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 181)=A.sample 1 2 .second := by
  rw [eval_atom,read_prime _ (show Nat.Prime 181 by decide +kernel)]
  rfl

lemma key191 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 191)=A.sample 1 2 .third := by
  rw [eval_atom,read_prime _ (show Nat.Prime 191 by decide +kernel)]
  rfl

lemma key193 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 193)=A.sample 2 2 .first := by
  rw [eval_atom,read_prime _ (show Nat.Prime 193 by decide +kernel)]
  rfl

lemma key197 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 197)=A.sample 2 2 .second := by
  rw [eval_atom,read_prime _ (show Nat.Prime 197 by decide +kernel)]
  rfl

lemma key199 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 199)=A.sample 2 2 .third := by
  rw [eval_atom,read_prime _ (show Nat.Prime 199 by decide +kernel)]
  rfl

lemma key211 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 211)=A.sample 0 3 .first := by
  rw [eval_atom,read_prime _ (show Nat.Prime 211 by decide +kernel)]
  rfl

lemma key223 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 223)=A.sample 0 3 .second := by
  rw [eval_atom,read_prime _ (show Nat.Prime 223 by decide +kernel)]
  rfl

lemma key227 (r d : ℝ) :
    val (LineJet.edge (A.values a p w) r d) (atom 227)=A.sample 0 3 .third := by
  rw [eval_atom,read_prime _ (show Nat.Prime 227 by decide +kernel)]
  rfl

end Axes

end LineBasis
