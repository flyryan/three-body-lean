module

public import LineApex.Seeds
public import LineApex.Check

@[expose] public section
namespace LineApex
noncomputable section
open scoped Matrix Classical
open LineJet LineJet.Expr Finset

open LineRibbon (Form put poly term trans clk vert direct)

def validForm (t : Form) := t.all fun b =>
  b.2.all fun j => decide (j ∈ smallKeys ∧ 13≤j)

variable {s : Data} {l : List ℕ} {u : Form}

def readings (s : Data) := fetch s.rate (direct s)

lemma strip {i : ℕ} (hi : 13 ≤ i) : assign s i=readings s i := by
  unfold assign readings
  split <;> first | rfl | omega

lemma letters (s : Data) (h : ∀ j∈l,j∈smallKeys ∧ 13≤j) :
    read (edge (assign s) 0 0) l.prod=(l.map (readings s)).prod := by
  induction l with
  | nil => simp [read_one]
  | cons x l ih =>
    rw [List.prod_cons,read_mul,ih (fun j a=>h j (by simp [a])),List.map_cons,List.prod_cons]
    exact congrArg (· * _) (by
      simpa only [eval_atom] using
        (letter (assign s) x (h _ (by simp)).1 0 0).trans (strip (s:=s) (i:=x) (h x (by simp)).2))

lemma eval_poly (s : Data) (h : validForm u=true) :
    val (edge (assign s) 0 0) (poly u)=put (readings s) u := by
  induction u with
  | nil => rw [poly,eval_nat,Nat.cast_zero,put]
  | cons b u ih =>
    rcases b with ⟨n,l⟩
    rw [validForm,List.all_cons,Bool.and_eq_true] at h
    have f : ∀ j∈l,j∈smallKeys ∧ 13≤j := by
      simpa only [List.all_eq_true,decide_eq_true_eq] using h.1
    rw [poly,eval_add,eval_mul,eval_integer,eval_atom,letters s f,ih h.2,put]

lemma clock (s : Data) : val (edge (assign s) 0 0) clk=s.a :=
  letter _ 5 (by decide) _ _
lemma transverse (s : Data) : val (edge (assign s) 0 0) trans=s.wide :=
  letter _ 7 (by decide) _ _
lemma axial (s : Data) : val (edge (assign s) 0 0) vert=s.high :=
  letter _ 11 (by decide) _ _

lemma evaluate (s : Data) (h : validForm u=true) (k : ℕ) :
    val (edge (assign s) 0 0) (term u k)=put (readings s) u * s.wide^k := by
  rw [term,eval_mul,eval_poly s h,eval_pow,transverse]

lemma good00 : validForm t00=true := by decide +kernel
lemma good01 : validForm t01=true := by decide +kernel
lemma good02 : validForm t02=true := by decide +kernel
lemma good10 : validForm t10=true := by decide +kernel
lemma good11 : validForm t11=true := by decide +kernel
lemma good12 : validForm t12=true := by decide +kernel
lemma good20 : validForm t20=true := by decide +kernel
lemma good21 : validForm t21=true := by decide +kernel
lemma good30 : validForm t30=true := by decide +kernel

end

end LineApex
