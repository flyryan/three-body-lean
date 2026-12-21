module

public import LineRibbon.Seeds

@[expose] public section
namespace LineRibbon
noncomputable section
open scoped Matrix Classical
open LineJet LineJet.Expr Finset


/-! Term lists use a prime for each reading.
Powers count repetitions. The scalar letters 5, 7 and 11 are kept
outside these lists as the clock, transverse weight and axial weight. -/

abbrev Form := List (ℤ × List ℕ)

def poly : Form → Expr
  | [] => 0
  | (v,l)::rest => integer v * atom l.prod + poly rest

def put {R : Type} [CommRing R] (f : ℕ→R) : Form → R
  | [] => 0
  | (v,l)::rest => (v:R) * (l.map f).prod + put f rest

def heavy (i : ℕ) : Bool := 61 ≤ i

def fits (k : ℕ) (u : Form) : Bool :=
  u.all fun b=>decide ((b.2.filter heavy).length ≤ k) &&
    b.2.all fun j=>decide (j ∈ smallKeys ∧ 13≤j)

variable {s : Data} {E : Env} {l : List ℕ} {u : Form} {k : ℕ}

lemma letters (h : ∀ j∈l,j∈smallKeys ∧ 13≤j) (r d : ℝ) :
    read (edge E r d) l.prod=(l.map E).prod := by
  induction l with
  | nil => simp [read_one]
  | cons x l ih =>
    rw [List.prod_cons,read_mul,ih (fun j a=>h j (by simp [a])),List.map_cons,List.prod_cons]
    exact congrArg (· * _) (by
      simpa only [eval_atom] using letter E x (h _ (by simp)).1 r d)

lemma eval_poly (h : fits k u=true) (E : Env) (r d : ℝ) :
    val (edge E r d) (poly u)=put E u := by
  induction u with
  | nil => rw [poly,eval_nat,Nat.cast_zero,put]
  | cons b u ih =>
    rcases b with ⟨n,l⟩
    rw [fits,List.all_cons,Bool.and_eq_true,Bool.and_eq_true] at h
    have f : ∀ j∈l,j∈smallKeys ∧ 13≤j := by
      simpa only [List.all_eq_true,decide_eq_true_eq] using h.1.2
    rw [poly,eval_add,eval_mul,eval_integer,eval_atom,letters f,ih h.2,put]

/-- A common factor can be included once for each moment of order
at least three. This also covers a direction approaching an eigenline. -/
def wrap {R : Type} [CommRing R] (b : R) (F : ℕ→R) (i : ℕ) :=
  if heavy i then b*F i else F i

def weigh {R : Type} [CommRing R] (b : R) (F : ℕ→R) (k : ℕ) : Form → R
  | [] => 0
  | (v,l)::q => (v:R)*b^(k-(l.filter heavy).length)*(l.map F).prod+weigh b F k q

variable {R : Type} [CommRing R]

lemma products (b : R) (F : ℕ→R) (l : List ℕ) :
    (l.map (wrap b F)).prod=b^(l.filter heavy).length*(l.map F).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    cases h : heavy i <;> simp [wrap,h,ih,pow_succ] <;> ring

lemma unwrap (b : R) (F : ℕ→R) (h : fits k u=true) :
    weigh b (wrap b F) k u=b^k*put F u := by
  induction u with
  | nil => simp [weigh,put]
  | cons a u ih =>
    rcases a with ⟨v,l⟩
    rw [fits,List.all_cons,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [weigh,put,ih h.2,products,mul_add]
    have r : b^(k-(l.filter heavy).length)*b^(l.filter heavy).length=b^k := by
      rw [←pow_add,Nat.sub_add_cancel h.1.1]
    linear_combination (v:R)*(l.map F).prod*r

end

end LineRibbon
