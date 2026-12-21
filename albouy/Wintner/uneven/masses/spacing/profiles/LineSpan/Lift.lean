module

public import LineSpan.Terms

@[expose] public section
noncomputable section
namespace LineSpan
open scoped Matrix Classical
open LineJet LineJet.Expr


/-- Test divisibility by the clock multiplier and compute the leading
coefficient after dividing it out. A false flag has no mathematical use. -/
def gatherTop (P W : Expr) (d : ℕ) : Terms→Test
  | [] => (true,0)
  | (k,b)::us =>
    let j:=top P W (d+1) d (k/5)
    let l:=gatherTop P W d us
    (decide (5∣k) && j.1 && l.1,integer b*j.2+l.2)

def collectTop (P W : Expr) (d : ℕ) (q : Expr) : Test :=
  boost (rat 1 q.den) (gatherTop P W d q.terms)

def lifted (p : Plan) (n : ℕ) (P W : Expr) (d : ℕ) (q : Expr) :=
  let j:=collectTop P W d (row p n)
  usable p n && j.1 && zeroTest (j.2-q)

variable {E : Env} {F : ℝ→Env} {P W : Expr} {d : ℕ}

lemma gatherTop_correct (h : Track E F P W) {l : Terms}
    (v : (gatherTop P W d l).1=true) :
    ∃ f, AtMost d f (val E (gatherTop P W d l).2) ∧ ∀ x,value (F x) l=x*f x := by
  induction l with
  | nil =>
    simp only [gatherTop,eval_nat,Nat.cast_zero]
    exact ⟨_,AtMost.zero d,fun _=>by simp [value]⟩
  | cons z l ih =>
    obtain ⟨k,b⟩:=z
    simp only [gatherTop,Bool.and_eq_true,decide_eq_true_eq] at v ⊢
    obtain ⟨f,i,g⟩:=ih v.2
    rw [eval_add,eval_mul,eval_integer]
    refine ⟨_,((top_correct h v.1.2).scale ↑b).plus i,?_⟩
    intro x
    rw [value,g]
    dsimp only
    rw [key_value _ v.1.1 (by decide),h.a]
    ring

lemma lifted_correct (h : Track E F P W) {p : Plan} {n : ℕ} {q : Expr}
    (z : lifted p n P W d q=true) :
    usable p n=true ∧
    ∃ f, AtMost d f (val E q) ∧ ∀ x,val (F x) (row p n)=x*f x := by
  simp only [lifted,collectTop,boost,Bool.and_eq_true] at z
  refine ⟨z.1.1,?_⟩
  obtain ⟨f,b,g⟩:=gatherTop_correct h z.1.2
  rw [←eq_of_test _ _ _ z.2,eval_mul,eval_rat,Int.cast_one]
  refine ⟨_,b.scale _,fun x=>?_⟩
  rw [val,g]
  ring

end LineSpan
