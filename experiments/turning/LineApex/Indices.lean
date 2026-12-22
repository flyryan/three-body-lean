module

public import LineJet.Finish

@[expose] public section
namespace LineApex
noncomputable section
open scoped Matrix Classical
open LineJet LineJet.Expr Finset


/-! A projection of the same edge polynomials as in LineJet.
Order eleven needs all mixed monomials of cost at most eight,
with weights one and two on the two edge variables. -/

def keys : List ℕ := [1,2,3,4,6,8,9,12,16,18,24,27,32,36,48,54,64,72,81,96,108,128,144,192,256]
def takeKey (k : ℕ) := k.gcd 20736
def leaveKey (k : ℕ) := k / takeKey k
def allowed (k : ℕ) :=
  decide (takeKey k ∈ keys) && (leaveKey k%2 != 0) && (leaveKey k%3 != 0)
def safe (a : Expr) := a.terms.all fun x=>allowed x.1

structure Rows (E : Env) (p : Plan) (s : Data) : Prop extends Seeds E p s where
  extra : ∀ i k, k∈keys → Pure E (p.map k i) (s.obs i (study E k))

def collect (M : ℕ→Expr) : Terms→Expr
  | [] => 0
  | (k,w)::l => integer w * atom (leaveKey k) * M (takeKey k) + collect M l

/-! Add projected terms in pairs to keep intermediate lists short.
Each pass preserves the value for every environment. -/

def unite (x y : Expr) : Expr :=
  if x.den=y.den then ⟨merge x.terms y.terms,x.den,x.live⟩ else x+y

def baseSum : List Expr → Expr
  | [] => 0
  | a::l => a + baseSum l

def join : List Expr → List Expr
  | a::b::l => unite a b :: join l
  | l => l

def total : ℕ → List Expr → Expr
  | 0,l => baseSum l
  | n+1,l => total n (join l)

lemma unite_val (E : Env) (x y : Expr) :
    val E (unite x y)=val E x+val E y := by
  unfold unite
  split
  · rename_i h
    simp only [LineJet.Expr.val,value_merge,h,add_div]
  · exact eval_add ..

lemma base_join (E : Env) (l : List Expr) :
    val E (baseSum (join l))=val E (baseSum l) := by
  induction l using join.induct with
  | case1 a b l ih =>
    rw [join,baseSum,baseSum,baseSum,eval_add,unite_val,ih,eval_add,eval_add,add_assoc]
  | case2 v h =>
    match v with
    | [] => rfl
    | [_] => rfl
    | a::b::l => exact False.elim (h a b l rfl)

lemma total_val (E : Env) (n : ℕ) (l : List Expr) :
    val E (total n l)=val E (baseSum l) := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih => rw [total,ih,base_join]

def node (M : ℕ→Expr) (x : ℕ × ℤ) :=
  integer x.2 * atom (leaveKey x.1) * M (takeKey x.1)

def gather (M : ℕ→Expr) (t : Terms) := total 9 (t.map (node M))

lemma gather_val (E : Env) (M : ℕ→Expr) (t : Terms) :
    val E (gather M t)=val E (collect M t) := by
  rw [gather,total_val]
  induction t with
  | nil => rfl
  | cons z t ih =>
    rcases z with ⟨k,c⟩
    rw [List.map_cons,baseSum,eval_add,ih,collect,eval_add]
    rfl

def reduce (M : ℕ→Expr) (a : Expr) := rat 1 a.den * gather M a.terms

variable {E : Env} {p : Plan} {q : Tape} {s : Data} {x : Positions}
  {n k : ℕ} {c i : Slot} {q₀ : Blocks} {J : ℕ→Expr}

lemma pair (E : Env) (h : allowed k=true) (a b : ℝ) :
    read (edge E a b) (leaveKey k)=read E (leaveKey k) := by
  simp only [allowed,Bool.and_eq_true,bne_iff_ne] at h
  exact read_edge _ _ (fun r=>h.1.2 (Nat.mod_eq_zero_of_dvd r))
    (fun r=>h.2 (Nat.mod_eq_zero_of_dvd r)) _ _

lemma separate (E : Env) (h : allowed k=true) :
    study E k=read E (leaveKey k) • study E (takeKey k) := by
  ext a b
  have t : leaveKey k * takeKey k=k:=Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  exact (congrArg (read (edge E a b)) t).symm.trans
    ((read_mul _ _ _).trans (by rw [pair E h];rfl))

lemma result (h : Rows E p s) (i : Slot) (a b : ℝ) (L : Terms)
    (r : L.all (fun z=>allowed z.1)=true) :
    val (edge E a b) (collect (fun j=>p.map j i) L)=
      s.obs i (fun u v=>value (edge E u v) L) := by
  induction L with
  | nil =>
    change val _ (ofNat(0))=s.obs i 0
    rw [eval_nat,Nat.cast_zero,map_zero]
  | cons z L ih =>
    rcases z with ⟨k,c⟩
    rw [List.all_cons,Bool.and_eq_true] at r
    have t : takeKey k ∈ keys:=of_decide_eq_true
      (((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp r.1).1).1)
    have e : (fun u v=>value (edge E u v) ((k,c)::L))=
        (c:ℝ) • study E k + fun u v=>value (edge E u v) L := by
      funext u v
      rfl
    rw [collect,eval_add,eval_mul,eval_mul,eval_integer,eval_atom,pair E r.1,
      h.extra _ _ t,ih r.2,e,separate E r.1,map_add,map_smul,map_smul,
      smul_eq_mul,smul_eq_mul,mul_assoc]

lemma reduction (h : Rows E p s) (i : Slot) (a b : ℝ) {v : Expr} (z : safe v=true) :
    val (edge E a b) (reduce (fun j=>p.map j i) v)=
      s.obs i (fun w t=>val (edge E w t) v) := by
  have e : (fun w t=>val (edge E w t) v)=
      (1/(v.den:ℝ)) • (fun w t=>value (edge E w t) v.terms) := by
    funext w t
    simp only [LineJet.Expr.val,Pi.smul_apply,smul_eq_mul]
    ring
  rw [reduce,eval_mul,eval_rat,Int.cast_one,gather_val,result h i a b _ z,e,map_smul,smul_eq_mul]

end

end LineApex
