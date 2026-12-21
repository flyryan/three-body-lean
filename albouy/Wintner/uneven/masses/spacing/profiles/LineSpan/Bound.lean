module

public import LineSpan.Table
public import Mathlib.Algebra.Polynomial.Degree.Operations

@[expose] public section
noncomputable section
namespace LineSpan
open scoped Matrix Classical
open Polynomial

/-- A uniform bound and the coefficient at the bound, which may be zero. -/
def AtMost (n : ℕ) (f : ℝ→ℝ) (u : ℝ) :=
  ∃ p : ℝ[X], p.natDegree≤n ∧ p.coeff n=u ∧ ∀ x,p.eval x=f x

namespace AtMost
variable {d e : ℕ} {f g : ℝ→ℝ} {b c : ℝ}

lemma plus (h : AtMost d f b) (k : AtMost d g c) :
    AtMost d (fun x=> f x + g x) (b+c) := by
  obtain ⟨P,i,j,u⟩:=h
  obtain ⟨Q,l,m,v⟩:=k
  exact ⟨P+Q,natDegree_add_le_of_degree_le i l,by rw [coeff_add,j,m],
    fun x=>by rw [eval_add,u,v]⟩

lemma times (h : AtMost d f b) (k : AtMost e g c) :
    AtMost (d+e) (fun x=> f x*g x) (b*c) := by
  obtain ⟨P,i,j,u⟩:=h
  obtain ⟨Q,l,m,v⟩:=k
  exact ⟨P*Q,natDegree_mul_le.trans (Nat.add_le_add i l),
    by rw [coeff_mul_add_eq_of_natDegree_le i l,j,m],fun x=>by rw [eval_mul,u,v]⟩

lemma const (d : ℕ) (b : ℝ) :
    AtMost d (fun _=>b) (if d=0 then b else 0) :=
  ⟨C b,by simp,coeff_C,fun _=>by simp⟩

lemma zero (d : ℕ) : AtMost d (fun _=>0) 0 := by
  simpa using const d 0

lemma scale (b : ℝ) (h : AtMost d f c) :
    AtMost d (fun x=>b*f x) (b*c) := by
  simpa using (const 0 b).times h

lemma linear : AtMost 1 id 1 :=
  ⟨X,by simp,by simp,fun _=>by simp⟩

lemma affine (b c : ℝ) : AtMost 1 (fun x=> b*x+c) b := by
  simpa using (linear.scale b).plus (const 1 c)

lemma quadratic (b c v : ℝ) : AtMost 2 (fun x=> b*x^2+c*x+v) b := by
  have g : AtMost 2 (fun x=> c*x) 0 := by simpa using (const 1 c).times linear
  simpa [pow_two] using (((linear.times linear).scale b).plus g).plus (const 2 v)

end AtMost

end LineSpan
