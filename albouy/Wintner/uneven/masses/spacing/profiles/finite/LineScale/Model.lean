module

public import LineScale.Series

@[expose] public section
namespace LineScale
noncomputable section
open LineDigits Finset
variable {R : Type} [Field R] [CharZero R]


structure Model (R : Type) where
  k : R
  n : R
  w : R
  u : Fin 6 → R

/-- A common coefficient (false) or a linear response (true) in six inputs. -/
def Same (q : Model R) (lin : Bool) (x : Fin 6 → Pack) (r : R) : Prop :=
  if lin then ∑ i : Fin 6,q.u i * Pack.read q.k q.n q.w (x i)=r
  else ∀ i,Pack.read q.k q.n q.w (x i)=r

variable {q : Model R} {lin : Bool} {x y : Fin 6 → Pack} {a b : R}
omit [CharZero R]

lemma Same.const {v : Pack} (e : Pack.read q.k q.n q.w v=a) :
    Same q false (fun _=>v) a := by
  simp [Same,e]

lemma Same.zero : Same q lin (fun _=>Pack.lit 0) 0 := by
  cases lin <;> simp [Same]

lemma Same.lit (i : ℕ) : Same q false (fun _=>Pack.lit i) i :=
  Same.const (Pack.read_lit ..)

lemma Same.add (u : Same q lin x a) (v : Same q lin y b) :
    Same q lin (fun i=>x i+y i) (a+b) := by
  cases lin
  · simp only [Same,Bool.false_eq_true,ite_false] at *
    exact fun i=>by rw [Pack.read_plus,u i,v i]
  simp only [Same,ite_true,Pack.read_plus,mul_add,sum_add_distrib] at *
  exact congrArg₂ (·+·) u v

lemma Same.neg (u : Same q lin x a) : Same q lin (fun i=> -x i) (-a) := by
  cases lin
  · simp only [Same,Bool.false_eq_true,ite_false] at *
    exact fun i=>by rw [Pack.read_neg,u i]
  simp only [Same,ite_true,Pack.read_neg,mul_neg,sum_neg_distrib] at *
  exact congrArg Neg.neg u

lemma Same.mul (u : Same q false x a) (v : Same q lin y b) :
    Same q lin (fun i=>x i*y i) (a*b) := by
  simp only [Same,Bool.false_eq_true,ite_false] at u
  cases lin
  · simp only [Same,Bool.false_eq_true,ite_false] at v ⊢
    exact fun i=>by rw [Pack.read_mul,u i,v i]
  simp only [Same,ite_true] at v ⊢
  rw [←v,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _=>by rw [Pack.read_mul,u i,mul_left_comm]

lemma Same.times (u : Same q lin x a) (v : Same q false y b) :
    Same q lin (fun i=>x i*y i) (a*b) := by
  simp only [Same,Bool.false_eq_true,ite_false] at v
  cases lin
  · simp only [Same,Bool.false_eq_true,ite_false] at u ⊢
    exact fun i=>by rw [Pack.read_mul,u i,v i]
  simp only [Same,ite_true] at u ⊢
  rw [←u,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _=>by rw [Pack.read_mul,v i,mul_assoc]

lemma Same.cast (u : Same q lin x a) (e : a=b) : Same q lin x b := by rw [←e];exact u

lemma Same.congr (u : Same q lin x a) (e : ∀ i,x i=y i) : Same q lin y a := by
  rw [←funext e];exact u

lemma Same.total {f : Fin 6 → ℕ → Pack} {g : ℕ→R} {n : ℕ}
    (e : ∀ j,0<j → j≤n → Same q lin (fun i=>f i j) (g j)) :
    Same q lin (fun i=>collect (f i) n) (∑ t∈range n,g (t+1)) := by
  induction n with
  | zero=>rw [sum_range_zero];exact Same.zero
  | succ n ih=>
    rw [sum_range_succ]
    exact (ih (fun j m w=>e j m (by omega))).add (e (n+1) (by omega) le_rfl)

end

end LineScale
