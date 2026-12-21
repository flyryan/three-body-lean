module

public import LinePath.Degree

@[expose] public section
noncomputable section
namespace LinePath
open LineGuard LineSeries Four Set Filter Topology
open scoped Matrix Classical
open Polynomial
variable {n k m : ℕ} {flat : Prop} {d : Seed ℝ}

/-- Polynomial traces on a punctured line. -/
def OnLine (n : ℕ) (F : ℝ→ℝ) :=
  ∃ P : ℝ[X], P.natDegree≤n ∧ ∀ a:ℝ, a ≠ 0 → F a = P.eval a

def Everywhere (n : ℕ) (F : ℝ→ℝ) :=
  ∃ P : ℝ[X], P.natDegree≤n ∧ ∀ a:ℝ, F a = P.eval a

lemma line_identical {p q : ℝ[X]}
    (h : ∀ x : ℝ, x≠0 → p.eval x=q.eval x) : p=q :=
  eq_of_infinite_eval_eq _ _ ((Set.Ioi_infinite (0:ℝ)).mono fun x hx =>
    h x (ne_of_gt (Set.mem_Ioi.mp hx)))

lemma expansion {p : ℝ[X]} (h : p.natDegree ≤ n) (x : ℝ) :
    p.eval x = ∑ i ∈ Finset.range (n+1), p.coeff i*x^i := by
  have e := congrArg (eval x) (p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le h))
  simpa only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X] using e

lemma affine {F : ℝ→ℝ} (hn : 0<n) (f : Everywhere n F)
    (g : Everywhere n (fun a=>F (a^n))) (x : ℝ) :
    F x = F 0 + x*(F 1-F 0) := by
  obtain ⟨p,_,hp⟩ := f
  obtain ⟨q,dq,hq⟩ := g
  have he : p.comp (X^n) = q := by
    apply line_identical
    intro t _
    rw [eval_comp,eval_pow,eval_X,←hp]
    exact hq t
  rw [←he,natDegree_comp,natDegree_X_pow] at dq
  have ht : p.natDegree ≤ 1 := by
    apply le_of_mul_le_mul_right _ hn
    rwa [one_mul]
  rw [hp,hp,hp,expansion ht,expansion ht,expansion ht]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  ring

/-- A variable of the full remaining weight occurs only linearly.
The coefficient cannot depend on the gravitational parameter. -/
theorem slope {F : ℝ→ℝ→ℝ} (hn : 0<n)
    (f : ∀ a:ℝ, a≠0 → Everywhere n (F a))
    (g : ∀ a:ℝ, a≠0 → Everywhere n (fun x=>F a (x^n)))
    (u : OnLine n (fun a=>F a 0)) (v : OnLine n (fun a=>F a 1))
    (w : OnLine n (fun a=>F a (a^n))) (a : ℝ) (ha : a≠0) (x : ℝ) :
    F a x = F a 0 + x*(F 1 1-F 1 0) := by
  have h (t : ℝ) (ht : t≠0) := affine hn (f t ht) (g t ht)
  obtain ⟨p,hp,ep⟩ := u
  obtain ⟨q,hq,eq⟩ := v
  obtain ⟨r,hr,er⟩ := w
  dsimp only at ep eq er
  have he : (q-p)*X^n = r-p := by
    apply line_identical
    intro t ht
    rw [eval_mul,eval_pow,eval_X,eval_sub,eval_sub,←ep t ht,←eq t ht,←er t ht]
    rw [h t ht (t^n)]
    ring
  have hd : (q-p).natDegree = 0 := by
    by_cases hzero : q-p=0
    · simp [hzero]
    have d := (natDegree_sub_le r p).trans (max_le hr hp)
    rw [←he,natDegree_mul hzero (pow_ne_zero n X_ne_zero),natDegree_X_pow] at d
    omega
  have r1 : (q-p).eval a=(q-p).eval 1 := by
    rw [eq_C_of_natDegree_eq_zero hd,eval_C,eval_C]
  rw [eval_sub,eval_sub,←eq a ha,←ep a ha,←eq 1 one_ne_zero,←ep 1 one_ne_zero] at r1
  rw [h a ha x,r1]

end LinePath
