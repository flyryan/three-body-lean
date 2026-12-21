module

public import LineJet.Arithmetic

@[expose] public section
noncomputable section
namespace LineJet
open scoped Matrix Classical

/-! Two distinguished primes encode the powers of the two edge slopes.
Every application of a linear observation carries an explicit check that
all terms used are covered by the supplied moment table. -/

abbrev Observe := (ℝ → ℝ → ℝ) →ₗ[ℝ] ℝ

def low (k : ℕ) := k.gcd 1728
def high (k : ℕ) := k/low k
def accepts (g : ℕ) : Bool :=
  g==1 || g==2 || g==4 || g==8 || g==16 || g==32 || g==64 ||
  g==3 || g==6 || g==12
def validKey (k : ℕ) := accepts (low k) && (high k%2 != 0) && (high k%3 != 0)
def covers (a : Expr) := a.terms.all fun z => validKey z.1

def study (E : Env) (g : ℕ) (u v : ℝ) := read (edge E u v) g

def Known (E : Env) (f : Observe) (M : ℕ→Expr) : Prop :=
  ∀ g, accepts g=true → ∀ u v,Expr.val (edge E u v) (M g)=f (study E g)

def gather (M : ℕ→Expr) : Terms→Expr
  | [] => 0
  | z::l =>
    (Expr.integer z.2 * Expr.atom (high z.1)) * M (low z.1)+gather M l

def projected (M : ℕ→Expr) (a : Expr) := Expr.rat 1 a.den * gather M a.terms

variable {E : Env} {f : Observe} {M : ℕ→Expr}

lemma valid_high {k : ℕ} (r : validKey k=true) (E : Env) (u v : ℝ) :
    read (edge E u v) (high k)=read E (high k) := by
  have q:=r
  simp only [validKey,Bool.and_eq_true,bne_iff_ne] at q
  apply read_edge
  · exact fun a=>q.1.2 (Nat.mod_eq_zero_of_dvd a)
  exact fun a=>q.2 (Nat.mod_eq_zero_of_dvd a)

lemma study_high {k : ℕ} (r : validKey k=true) (E : Env) :
    study E k=read E (high k) • study E (low k) := by
  funext u v
  have e : high k*low k=k:=Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  change read (edge E u v) k=read E (high k)*read (edge E u v) (low k)
  exact (congrArg (read (edge E u v)) e).symm.trans
    ((read_mul _ _ _).trans (by rw [valid_high r]))

open Expr
lemma gathered (h : Known E f M) (u v : ℝ) (l : Terms)
    (r : l.all (fun z => validKey z.1)=true) :
    val (edge E u v) (gather M l)=f (fun p q=> value (edge E p q) l) := by
  induction l with
  | nil =>
    change val _ (ofNat(0))=f 0
    rw [eval_nat,Nat.cast_zero,map_zero]
  | cons z l ih =>
    rw [List.all_cons,Bool.and_eq_true] at r
    have d : accepts (low z.1)=true:=((Bool.and_eq_true _ _).mp
      ((Bool.and_eq_true _ _).mp r.1).1).1
    have e : (fun p q=>value (edge E p q) (z::l))=
        (z.2:ℝ) • study E z.1 + fun p q=>value (edge E p q) l := by
      funext p q
      rfl
    rw [gather,eval_add,eval_mul,eval_mul,eval_integer,eval_atom,valid_high r.1,
      h _ d,ih r.2,e,study_high r.1,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_assoc]

lemma observation (h : Known E f M) (u v : ℝ) {a : Expr} (r : covers a=true) :
    val (edge E u v) (projected M a)=f (fun p q=>val (edge E p q) a) := by
  have e : (fun p q=>val (edge E p q) a)=
      (1/(a.den:ℝ)) • (fun p q=>value (edge E p q) a.terms) := by
    funext p q
    simp only [val,Pi.smul_apply,smul_eq_mul]
    ring
  rw [projected,eval_mul,eval_rat,Int.cast_one,gathered h u v _ r,e,map_smul,smul_eq_mul]

end LineJet
