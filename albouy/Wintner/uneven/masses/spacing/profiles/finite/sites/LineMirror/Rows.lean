module

public import LineMirror.Cross

@[expose] public section
namespace LineMirror
noncomputable section
open scoped Matrix Classical
open Four Horizon Beam LineGuard LineCurve Set Filter Topology


open LineCensus MvPolynomial
variable {p : Eqn} {N : ℕ} {a : ℝ}

def demanded (a b c : ℝ) := ∃ m, OptionAt m a b c

def line (C : Finset ℝ) (a b : ℝ) :=
  C.filter (fun c=>a≤c ∧ demanded a b c)

lemma first_inj (t : 0<a) : Function.Injective (first a) := by
  intro x y h
  dsimp [first] at h
  exact mul_left_cancel₀ (by norm_num : (2:ℝ)≠0)
    ((div_left_inj₀ t.ne').mp (add_left_cancel h))

lemma last_inj (t : 0<a) (b : ℝ) : Function.Injective (last a b) := by
  intro x y h
  dsimp [last] at h
  exact mul_left_cancel₀ (by norm_num : (2:ℝ)≠0)
    ((div_left_inj₀ t.ne').mp (add_left_cancel h))

lemma line_small (k : Barrier p) (h : Few p N) (t : 0<a) (b : ℝ)
    (z : aeval ![first a b,(6:ℝ)] p≠0) (C : Finset ℝ) : (line C a b).card ≤ N := by
  obtain ⟨R,y,j⟩:=vertical p h _ z
  refine le_trans (Finset.card_le_card_of_injOn (last a b) ?_ (last_inj t b).injOn) y
  intro c r
  obtain ⟨_,u,m,s⟩:=Finset.mem_filter.mp r
  exact j _ (restricted (normalized s u) k)

lemma lines (s : Safe p) (k : Barrier p) (h : Few p N) (t : 0<a)
    (B C : Finset ℝ) :
    ∑ b∈B,(line C a b).card ≤ N*(B.card+C.card) := by
  obtain ⟨R,y,j⟩:=horizontal p s h
  let bad (b : ℝ):=first a b∈R
  have c : (B.filter bad).card≤N :=
    le_trans (Finset.card_le_card_of_injOn (first a) (fun _ x=>(Finset.mem_filter.mp x).2)
      (first_inj t).injOn) y
  calc
    _ ≤ ∑ b∈B,(N+if bad b then C.card else 0) := by
      refine Finset.sum_le_sum fun b _=>?_
      by_cases w : bad b
      · rw [ite_eq_left w]
        exact (Finset.card_filter_le _ _).trans (Nat.le_add_left _ _)
      rw [ite_eq_right w,add_zero]
      exact line_small k h t b (fun e=>w (j _ e)) C
    _ = B.card*N+(B.filter bad).card*C.card := by
      rw [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Finset.sum_const]
      simp
    _ ≤ B.card*N+N*C.card := Nat.add_le_add_left (Nat.mul_le_mul_right _ c) _
    _ = _ := by ring

end

end LineMirror
