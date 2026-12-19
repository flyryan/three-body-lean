module

public import Lane.Symmetry

@[expose] public section
noncomputable section
namespace Lane
open Set Filter Topology Polynomial

open Four Tilt Horizon
open scoped Matrix
open Outbound.Example
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℝ} {u b : Row ι ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {i j a b₁ c d o l : ι}

namespace Mark
variable (s : Mark ι)


lemma distance (i : ι) (p : 0<s.X₀ i) {a : ι} (h : a=s.a ∨ a=s.b) :
    len (s.velocity i - s.velocity s.c) < len (s.velocity i - s.velocity a) := by
  have t : i≠s.a ∧ i≠s.b ∧ i≠s.c := by
    refine ⟨?_,?_,?_⟩ <;> intro e <;> simp [e,X₀] at p
  obtain ⟨A,B,C,_⟩ := s.examples
  have hi : s.velocity i = ![s.X₀ i,0,0] := by simp [velocity,Y₀,t.1,t.2.1]
  rw [C,sub_zero,hi,len,len,root_real,root_real]
  apply Real.sqrt_lt_sqrt (dot_nonneg _)
  rcases h with rfl|rfl
  · rw [A]
    norm_num [Matrix.vec3_dotProduct, Matrix.vecHead, Matrix.vecTail]
  rw [B]
  norm_num [Matrix.vec3_dotProduct, Matrix.vecHead, Matrix.vecTail]

lemma compare (h : ∀ i,0<m i) (t : a=s.a ∨ a=s.b) :
    force m s.velocity a 0 < force m s.velocity s.c 0 := by
  obtain ⟨A,B,C,_,D⟩ := s.examples
  have ha : s.velocity a 0=0 := by rcases t with rfl|rfl <;> simp [A,B]
  have hc : s.velocity s.c 0=0 := by simp [C]
  simp only [force,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,ha,hc,sub_zero]
  have w (i : ι) (l : 0<s.X₀ i) :
      (m i * (len (s.velocity i - s.velocity a))⁻¹ ^ 3) * s.velocity i 0 <
      (m i * (len (s.velocity i - s.velocity s.c))⁻¹ ^ 3) * s.velocity i 0 := by
    have o : 0<len (s.velocity i - s.velocity s.c) := by
      rw [C,sub_zero,len,root_real,Real.sqrt_pos]
      change 0 < ![s.X₀ i,s.Y₀ i,(0:ℝ)] ⬝ᵥ ![s.X₀ i,s.Y₀ i,(0:ℝ)]
      rw [Matrix.vec3_dotProduct]
      simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
      nlinarith [sq_nonneg (s.Y₀ i)]
    have e := one_div_lt_one_div_of_lt o (s.distance _ l t)
    simp only [one_div] at e
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ e (inv_nonneg.mpr (o.trans (s.distance i l t)).le)
        (by decide : (3:ℕ)≠0)) (h i)) l
  refine sum_lt_sum (fun i _=>?_) ⟨s.d,mem_univ _,w s.d D⟩
  by_cases z : i=s.a ∨ i=s.b ∨ i=s.c
  · rcases z with rfl|rfl|rfl <;> simp [A,B,C]
  simp only [not_or] at z
  exact (w i (s.above i z.1 z.2.1 z.2.2)).le

end Mark

end Lane
