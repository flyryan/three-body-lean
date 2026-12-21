module

public import LinePairs.Slices

@[expose] public section
namespace LinePairs
noncomputable section
open LineRadial LineVary LineBuild LineGrain LineScale LineMarks Finset
variable {K : Type} [Field K] [CharZero K]
variable {I : Type} [Fintype I] {d : Table I K} {p : Params K}

open Polynomial

theorem pinned (i : I) (h : Data p d) (t : Admissible p)
    {f : K[X]} (m : f.natDegree≤2) {b : K} (n : b≠0)
    (z : ∀ r w,Accepts d r w → eval r f + b*w=0) : Bound d 18 := by
  refine graph i h t (C (-(b⁻¹))*f) ?_ ?_
  · refine natDegree_mul_le.trans ?_
    rw [natDegree_C,zero_add]
    exact m
  intro r w e
  have u:=z r w e
  rw [eval_mul,eval_C]
  apply mul_left_cancel₀ n
  calc
    b*w = -eval r f := by rw [eq_neg_iff_add_eq_zero,add_comm]; exact u
    _ = b*(-b⁻¹ * eval r f) := by rw [←mul_assoc,mul_neg,mul_inv_cancel₀ n]; ring1

lemma vacuous (d : Table I K) (v : ∀ r w,¬Accepts d r w) : Bound d 18 :=
  ⟨∅,by simp,fun r w e=>(v r w e).elim⟩

lemma forced (f : low6 p=0) (e : high8 p=0) : p.a=0 ∧ p.d=0 := by
  have u : p.a= -480*(high8 p+11/14*low6 p) := by
    unfold high8 low6
    ring1
  have v : p.d=20*low6 p + (35/24)*p.a := by
    unfold low6
    ring1
  have a : p.a=0 := by rw [u,e,f];ring1
  exact ⟨a,by rw [v,a,f];ring1⟩

lemma bound8 (d : Table I K) : (foot (screen d 8)).natDegree ≤ 2 :=
  (degrees d 8).width_bound (by decide) 0

lemma bound9 (d : Table I K) : (foot (screen d 9)).natDegree ≤ 2 :=
  (degrees d 9).width_bound (by decide) 0

end

end LinePairs
