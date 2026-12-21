module

public import LineJet.Finish

@[expose] public section
noncomputable section
namespace LineSpan
open scoped Matrix Classical
open LineJet LineJet.Expr

/-- Extra mixed moments needed when the second ordinary moment is not
in the initial plane. Only the coverage proof changes. -/
def acceptsAll (g : ℕ) := accepts g || g==24 || g==48 || g==9 || g==18 ||
  g==36 || g==27

def useKey (k : ℕ) := acceptsAll (low k) && (high k%2 != 0) && (high k%3 != 0)
def safe (a : Expr) := a.terms.all fun z => useKey z.1
def Supplied (E : Env) (f : Observe) (M : ℕ→Expr) : Prop :=
  ∀ g, acceptsAll g=true → ∀ u v,Expr.val (edge E u v) (M g)=f (study E g)

variable {E : Env} {f : Observe} {M : ℕ→Expr}

lemma high_valid {k : ℕ} (r : useKey k=true) (E : Env) (u v : ℝ) :
    read (edge E u v) (high k)=read E (high k) := by
  have q:=r
  simp only [useKey,Bool.and_eq_true,bne_iff_ne] at q
  apply read_edge
  · exact fun a=>q.1.2 (Nat.mod_eq_zero_of_dvd a)
  exact fun a=>q.2 (Nat.mod_eq_zero_of_dvd a)

lemma high_study {k : ℕ} (r : useKey k=true) (E : Env) :
    study E k=read E (high k) • study E (low k) := by
  funext u v
  have e : high k*low k=k:=Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  change read (edge E u v) k=read E (high k)*read (edge E u v) (low k)
  exact (congrArg (read (edge E u v)) e).symm.trans
    ((read_mul _ _ _).trans (by rw [high_valid r]))

open Expr
lemma collect (h : Supplied E f M) (u v : ℝ) (l : Terms)
    (r : l.all (fun z => useKey z.1)=true) :
    val (edge E u v) (gather M l)=f (fun p q=> value (edge E p q) l) := by
  induction l with
  | nil =>
    change val _ (ofNat(0))=f 0
    rw [eval_nat,Nat.cast_zero,map_zero]
  | cons z l ih =>
    rw [List.all_cons,Bool.and_eq_true] at r
    have d : acceptsAll (low z.1)=true:=((Bool.and_eq_true _ _).mp
      ((Bool.and_eq_true _ _).mp r.1).1).1
    have e : (fun p q=>value (edge E p q) (z::l))=
        (z.2:ℝ) • study E z.1 + fun p q=>value (edge E p q) l := by
      funext p q
      rfl
    rw [gather,eval_add,eval_mul,eval_mul,eval_integer,eval_atom,high_valid r.1,
      h _ d,ih r.2,e,high_study r.1,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_assoc]

lemma applied (h : Supplied E f M) (u v : ℝ) {a : Expr} (r : safe a=true) :
    val (edge E u v) (projected M a)=f (fun p q=>val (edge E p q) a) := by
  have e : (fun p q=>val (edge E p q) a)=
      (1/(a.den:ℝ)) • (fun p q=>value (edge E p q) a.terms) := by
    funext p q
    simp only [val,Pi.smul_apply,smul_eq_mul]
    ring
  rw [projected,eval_mul,eval_rat,Int.cast_one,collect h u v _ r,e,map_smul,smul_eq_mul]

end LineSpan
