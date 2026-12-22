import ClocksFinal

/-! A finite-zero principle for the positive scaling parameter. -/
namespace Three.ScaleRay
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set


open Polynomial

/-- A rational function with no poles at positive arguments. -/
def Regular (f : ℝ → ℝ) : Prop :=
  ∃ p q : ℝ[X], (∀ t : ℝ, 0 < t → q.eval t ≠ 0) ∧
    ∀ t : ℝ, 0 < t → f t = p.eval t / q.eval t

namespace Regular
variable {f g : ℝ → ℝ}

theorem const (a : ℝ) : Regular (fun _ => a) :=
  ⟨C a,1,by simp,by simp⟩

theorem param : Regular (fun t => t) := ⟨X,1,by simp,by simp⟩

theorem reciprocal : Regular (fun t => t⁻¹) :=
  ⟨1,X,fun t h => by simpa using h.ne',by simp⟩

theorem congr (h : Regular f) (e : ∀ t : ℝ, 0 < t → f t = g t) : Regular g := by
  obtain ⟨p,q,n,v⟩ := h
  exact ⟨p,q,n,fun t a => (e t a).symm.trans (v t a)⟩

theorem add (h : Regular f) (k : Regular g) : Regular (fun t => f t + g t) := by
  obtain ⟨p,q,n,v⟩ := h
  obtain ⟨r,s,m,w⟩ := k
  refine ⟨p*s+r*q,q*s,fun t a => ?_,fun t a => ?_⟩
  · rw [eval_mul]
    exact mul_ne_zero (n t a) (m t a)
  · dsimp only
    rw [v t a, w t a,eval_add,eval_mul,eval_mul,eval_mul]
    field_simp [n t a,m t a]

theorem mul (h : Regular f) (k : Regular g) : Regular (fun t => f t * g t) := by
  obtain ⟨p,q,n,v⟩ := h
  obtain ⟨r,s,m,w⟩ := k
  exact ⟨p*r,q*s,fun t a => by rw [eval_mul]; exact mul_ne_zero (n t a) (m t a),
    fun t a => by dsimp only; rw [v t a,w t a,eval_mul,eval_mul,div_mul_div_comm]⟩

theorem neg (h : Regular f) : Regular (fun t => - f t) := by
  simpa only [neg_one_mul] using (const (-1)).mul h

theorem sub (h : Regular f) (k : Regular g) : Regular (fun t => f t - g t) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem pow (h : Regular f) (n : ℕ) : Regular (fun t => f t ^ n) := by
  induction n with
  | zero => simpa using const 1
  | succ n a => simpa only [pow_succ] using a.mul h

theorem sum {ι : Type*} {s : Finset ι} {u : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, Regular (u i)) : Regular (fun t => ∑ i ∈ s, u i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert a s n ih =>
    simp only [Finset.sum_insert n]
    exact (h a (by simp)).add (ih (fun i k => h i (Finset.mem_insert_of_mem k)))

theorem roots (h : Regular f) (v : ∃ t : ℝ, 0 < t ∧ f t ≠ 0) :
    {t : ℝ | 0 < t ∧ f t = 0}.Finite := by
  obtain ⟨p,q,n,w⟩ := h
  obtain ⟨a,x,y⟩ := v
  have hp : p ≠ 0 := by
    intro e
    exact y (by rw [w a x,e,eval_zero,zero_div])
  apply (finite_setOfPred_isRoot hp).subset
  rintro t ⟨k,z⟩
  change p.eval t = 0
  rw [w t k] at z
  exact (div_eq_zero_iff.mp z).resolve_right (n t k)

theorem unique (h : Regular f) (z : ∀ᶠ t in atTop, f t = 0) {s : ℝ} (k : 0 < s) :
    f s = 0 := by
  by_contra a
  obtain ⟨r,hr⟩ := (h.roots ⟨s,k,a⟩).bddAbove
  obtain ⟨t,l,y,g⟩ := (z.and ((eventually_gt_atTop (0:ℝ)).and (eventually_gt_atTop r))).exists
  exact g.not_ge (hr (show t ∈ {t : ℝ | 0 < t ∧ f t = 0} from ⟨y,l⟩))

end Regular

end
end Three.ScaleRay
