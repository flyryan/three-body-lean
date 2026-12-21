module

public import LineSign.Grid

@[expose] public section
namespace LineSign
open Finset

/-- The degree bound is required only for the first variable. -/
def Cap (n d : ℕ) (p : ℝ → ℝ → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℤ) (i j : ι → ℕ),
    (∀ w, i w ≤ d) ∧ (∑ w, |a w|) ≤ (n : ℤ) ∧
    ∀ x y, p x y=∑ w, a w*x^(i w)*y^(j w)

namespace Cap

variable {n m d e : ℕ} {p q : ℝ → ℝ → ℝ}

theorem lift (s : Cap n d p) (h : n≤m) (k : d≤e) : Cap m e p := by
  obtain ⟨ι,b,a,i,j,g,u,w⟩:=s
  exact ⟨ι,b,a,i,j,fun t=>(g t).trans k,u.trans (by exact_mod_cast h),w⟩

lemma mono (a : ℤ) (i j : ℕ) :
    Cap a.natAbs i (fun x y => (a:ℝ)*x^i*y^j) := by
  exact ⟨Unit,inferInstance,fun _=>a,fun _=>i,fun _=>j,
    fun _=>le_rfl,by simp,by intro x y;simp⟩

lemma left : Cap 1 1 (fun x _ => x) := by simpa using mono 1 1 0
lemma right : Cap 1 0 (fun _ y => y) := by simpa using mono 1 0 1
lemma atom (a : ℤ) : Cap a.natAbs 0 (fun _ _ => (a:ℝ)) := by simpa using mono a 0 0

lemma neg (s : Cap n d p) : Cap n d (fun x y => -p x y) := by
  obtain ⟨ι,b,a,i,j,g,u,w⟩:=s
  refine ⟨ι,b,fun t => -a t,i,j,g,by simpa using u,?_⟩
  intro x y
  simp only [w,Int.cast_neg,neg_mul,sum_neg_distrib]

lemma add (s : Cap n d p) (t : Cap m e q) :
    Cap (n+m) (max d e) (fun x y => p x y+q x y) := by
  obtain ⟨ι,c,a,i,j,g,u,w⟩:=s
  obtain ⟨κ,b,f,k,l,h,v,z⟩:=t
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim a f,Sum.elim i k,Sum.elim j l,?_,?_,?_⟩
  · rintro (r|r)
    · exact (g r).trans (le_max_left _ _)
    · exact (h r).trans (le_max_right _ _)
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Nat.cast_add]
    exact add_le_add u v
  · intro x y
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,w,z]

lemma mul (s : Cap n d p) (t : Cap m e q) :
    Cap (n*m) (d+e) (fun x y => p x y*q x y) := by
  obtain ⟨ι,c,a,i,j,g,u,w⟩:=s
  obtain ⟨κ,b,f,k,l,h,v,z⟩:=t
  refine ⟨ι × κ,inferInstance,fun r=>a r.1*f r.2,fun r=>i r.1+k r.2,fun r=>j r.1+l r.2,
    fun r=>Nat.add_le_add (g _) (h _),?_,?_⟩
  · simp only [Fintype.sum_prod_type,abs_mul,←mul_sum,←sum_mul,Nat.cast_mul]
    exact mul_le_mul u v (by positivity) (by positivity)
  · intro x y
    dsimp only
    rw [w,z,Fintype.sum_prod_type,sum_mul]
    apply sum_congr rfl
    intro r _
    rw [mul_sum]
    apply sum_congr rfl
    intro l _
    rw [Int.cast_mul,pow_add,pow_add]
    ring

lemma pow (s : Cap n d p) (k : ℕ) : Cap (n^k) (d*k) (fun x y=>p x y^k) := by
  induction k with
  | zero => simpa using atom 1
  | succ k ih =>
    simp only [pow_succ,Nat.mul_succ]
    exact ih.mul s

end Cap

end LineSign
