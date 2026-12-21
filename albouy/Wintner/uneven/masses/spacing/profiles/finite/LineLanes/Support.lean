module

public import LineLanes.Product

@[expose] public section
namespace LineLanes
open Polynomial
variable {a b k n j : ℕ} {A : Type} [AddCommGroup A]


def Killed (φ : ℕ → A) := ∀ j, (31:ℕ) • φ j = 0

noncomputable def sense (φ : ℕ → A) (P : ℕ[X]) :=
  P.sum fun i c => c • φ i

variable {φ : ℕ → A} {x y : A}

lemma sum (φ : ℕ → A) (P Q : ℕ[X]) : sense φ (P+Q)=sense φ P+sense φ Q := by
  unfold sense
  apply sum_add_index
  · simp
  simp [add_smul]

lemma atom (φ : ℕ → A) (a i : ℕ) : sense φ (C a*X^i)=a • φ i := by
  unfold sense
  rw [C_mul_X_pow_eq_monomial,sum_monomial_index]
  simp

lemma multiple (φ : ℕ → A) (a : ℕ) (P : ℕ[X]) :
    sense φ (C a*P)=a • sense φ P := by
  induction P using Polynomial.induction_on' with
  | add P Q i j => rw [mul_add,sum,sum,i,j,smul_add]
  | monomial n b =>
    rw [←C_mul_X_pow_eq_monomial,←mul_assoc,←map_mul,atom,atom,mul_smul]

/-- A single nonnegative integer stores a complete linear relation modulo
31. The bound on every coefficient will exclude carries between slots. -/
def Packet (φ : ℕ → A) (k a : ℕ) (x : A) :=
  ∃ P : ℕ[X],Small k P ∧ P.eval base=a ∧ sense φ P=x

lemma Killed.all (h : Killed φ) (P : ℕ[X]) : (31:ℕ) • sense φ P = 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q i j => rw [sum,smul_add,i,j,add_zero]
  | monomial n b =>
    rw [←C_mul_X_pow_eq_monomial,atom,smul_comm,h n,smul_zero]

lemma Packet.zero (φ : ℕ → A) : Packet φ 0 0 0 :=
  ⟨0,by simp [Small],by simp,by simp [sense]⟩

lemma Packet.plus (h : Packet φ k a x) (g : Packet φ n b y) :
    Packet φ (k+n) (a+b) (x+y) := by
  obtain ⟨P,f,rfl,rfl⟩:=h
  obtain ⟨Q,i,rfl,rfl⟩:=g
  exact ⟨P+Q,f.add i,eval_add,sum _ _ _⟩

lemma Packet.times (h : Packet φ k a x) (j : ℕ) :
    Packet φ (j*k) (j*a) (j • x) := by
  obtain ⟨P,f,rfl,rfl⟩:=h
  exact ⟨C j*P,f.scale _,by rw [eval_mul,eval_C],multiple _ _ _⟩

lemma Packet.raise (h : Packet φ k a x) (g : k≤n) :
    Packet φ n a x := by
  obtain ⟨P,f,rfl,rfl⟩:=h
  exact ⟨P,fun i=>(f i).trans g,rfl,rfl⟩

lemma Packet.coeff (φ : ℕ → A) (a j : ℕ) :
    Packet φ a (a*base^j) (a • φ j) := by
  refine ⟨C a*X^j,?_,by rw [eval_mul,eval_C,eval_pow,eval_X],atom _ _ _⟩
  intro i
  rw [C_mul_X_pow_eq_monomial,coeff_monomial,Finsupp.single_apply]
  split <;> simp

lemma Packet.equal (h : Packet φ k a x) (g : Packet φ n b y)
    (u : k<base) (v : n<base) (e : a=b) : x=y := by
  obtain ⟨P,f,rfl,rfl⟩:=h
  obtain ⟨Q,i,rfl,rfl⟩:=g
  rw [read_injective f i u v e]

end LineLanes
