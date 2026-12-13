module

public import ThreeBody.ShiftApex
public import ThreeBody.Scalene

/-! # Exchanging the longest two sides or the shortest two sides -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open ThreeBody.Uniform
open Scalene (Plane xy)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {X : Bodies E} {b s T τ : ℝ}

def scalene (Q : Bodies E) :=
  d12 Q ≠ d13 Q ∧ d12 Q ≠ d23 Q ∧ d13 Q ≠ d23 Q

omit [InnerProductSpace ℝ E] in
lemma scalene_of {b : ℝ} (he : Extreme b X) (hg : gap X ≠ 0) : scalene X := by
  exact ⟨sub_ne_zero.mp hg,
    (sub_ne_zero.mp (right_ne_zero_of_mul he.1.ne')).symm,
    (sub_ne_zero.mp (right_ne_zero_of_mul he.2.ne')).symm⟩

theorem Reverses.separated (h : Reverses M b s T X) :
    ∃ q v : ℝ → Bodies E, q 0 = X ∧ Drop M T q v ∧
      scalene (q 0) ∧ scalene (q T) ∧ gap (q 0)*gap (q T) < 0 := by
  obtain ⟨q,v,hq,H,he,h₀,ht,_⟩ := h
  have h₁ := mul_neg_of_neg_of_pos h₀ ht
  have h₂ : gap (q 0)*gap (q T) < 0 := by
    apply neg_of_mul_neg_right _ (sq_nonneg s)
    linarith only [h₁]
  exact ⟨q,v,hq,H,scalene_of (he 0 (left_mem_Icc.mpr H.time.le))
    (right_ne_zero_of_mul h₀.ne),scalene_of (he T (right_mem_Icc.mpr H.time.le))
    (right_ne_zero_of_mul ht.ne'),h₂⟩

def tent (a h : ℝ) : Bodies Plane := (xy 0 h,xy (-a) 0,xy a 0)

theorem tent_geometry (a h : ℝ) (ha : 0 < a) (hh : 0 < h) :
    triangle (tent a h) ∧ gap (tent a h) = 0 ∧ base (tent a h) = 3*a^2-h^2 := by
  simp only [triangle,Variational.independent,leftGap,rightGap,gap,base,d12,d23,d13,tent,xy,
    ← real_inner_self_eq_norm_sq,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_succ]
  norm_num
  constructor
  · nlinarith [mul_pos (sq_pos_of_pos ha) (sq_pos_of_pos hh)]
  ring

/-- Near a 5,5,6 triangle the shortest sides can swap, no matter how
small the allowed neighborhood and time. -/
theorem shortest_pair (hm : M.m₂ ≠ M.m₃) (hτ : 0 < τ)
    {N : Set (Bodies Plane)} (hN : N ∈ 𝓝 (tent 3 4)) :
    ∃ T ∈ Ioo 0 τ, ∃ X ∈ N, Reverses M 11 ((M.m₃-M.m₂)*11) T X := by
  obtain ⟨ht,he,hb⟩ := tent_geometry 3 4 (by norm_num) (by norm_num)
  norm_num at hb
  rw [← hb]
  exact exists_near hm ht he (by rw [hb];norm_num) hτ hN

/-- Near a 13,13,10 triangle the longest sides can swap. -/
theorem longest_pair (hm : M.m₂ ≠ M.m₃) (hτ : 0 < τ)
    {N : Set (Bodies Plane)} (hN : N ∈ 𝓝 (tent 5 12)) :
    ∃ T ∈ Ioo 0 τ, ∃ X ∈ N, Reverses M (-69) ((M.m₃-M.m₂)*(-69)) T X := by
  obtain ⟨ht,he,hb⟩ := tent_geometry 5 12 (by norm_num) (by norm_num)
  norm_num at hb
  rw [← hb]
  exact exists_near hm ht he (by rw [hb];norm_num) hτ hN

end ThreeBody.Release
