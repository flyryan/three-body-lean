module

public import ThreeBody.DropFamilies
public import ThreeBody.EnclosedFlow

/-! # A small closed neighborhood of the 5,5,6 triangle

All constants are rational. The norm on a product is the maximum of
the component norms. Distances between bodies use the Euclidean norm.
-/
@[expose] public section
noncomputable section
open Set Metric
open scoped RealInnerProductSpace NNReal
namespace ThreeBody.Release.Box
open ThreeBody.Uniform
open Scalene (Plane xy)
def masses : Masses := ⟨1,2,3,1,by norm_num,by norm_num,by norm_num,by norm_num⟩
def reference : State Plane := (tent 3 4,0)
def start : Bodies Plane := (xy (-1/10^9) 4,xy (-3) 0,xy 3 0)
def radius : ℝ≥0 := 1/1000
def innerRadius : ℝ≥0 := 1/10000
def region := closedBall reference (radius:ℝ)

lemma radius_val : (radius:ℝ) = 1/1000 := by norm_num [radius]
lemma small_val : (innerRadius:ℝ) = 1/10000 := by norm_num [innerRadius]

lemma lengths :
    ‖reference.1.2.1-reference.1.1‖ = 5 ∧
    ‖reference.1.2.2-reference.1.1‖ = 5 ∧
    ‖reference.1.2.2-reference.1.2.1‖ = 6 := by
  refine ⟨?_,?_,?_⟩ <;> apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp <;>
    simp only [reference,tent,xy,← real_inner_self_eq_norm_sq,PiLp.inner_apply,Real.inner_apply,
      Fin.sum_univ_succ] <;> norm_num

theorem initial : (start,(0:Bodies Plane)) ∈ closedBall reference (innerRadius:ℝ) := by
  rw [mem_closedBall_iff_norm,small_val]
  simp only [reference,tent,start,Prod.mk_sub_mk,Prod.norm_def,max_le_iff,sub_self,norm_zero]
  norm_num
  apply le_of_sq_le_sq _ (by norm_num)
  simp only [xy,← real_inner_self_eq_norm_sq,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_succ]
  norm_num

variable {Q V : Bodies Plane}

theorem gap_initial : gap start = -12/10^9 := by
  simp only [gap,d12,d13,start,xy,← real_inner_self_eq_norm_sq,PiLp.inner_apply,Real.inner_apply,
    Fin.sum_univ_succ]
  norm_num

lemma component_bounds (h : (Q,V) ∈ region) :
    (‖Q.1-reference.1.1‖ ≤ 1/1000 ∧ ‖Q.2.1-reference.1.2.1‖ ≤ 1/1000 ∧
      ‖Q.2.2-reference.1.2.2‖ ≤ 1/1000) ∧
    (‖V.1‖ ≤ 1/1000 ∧ ‖V.2.1‖ ≤ 1/1000 ∧ ‖V.2.2‖ ≤ 1/1000) := by
  rw [region,mem_closedBall_iff_norm,radius_val] at h
  simpa only [Prod.norm_def,max_le_iff,Prod.fst_sub,Prod.snd_sub,
    show reference.2 = 0 from rfl,sub_zero] using h

lemma close {u v a b : Plane} (hu : ‖u-a‖ ≤ 1/1000) (hv : ‖v-b‖ ≤ 1/1000) :
    ‖u-v‖ ∈ Icc (‖a-b‖-1/500) (‖a-b‖+1/500) := by
  have h := abs_norm_sub_norm_le (u-v) (a-b)
  rw [show u-v-(a-b) = u-a-(v-b) by abel] at h
  have hh := abs_le.mp (h.trans (norm_sub_le (u-a) (v-b)))
  constructor <;> linarith only [hu,hv,hh.1,hh.2]

lemma lengths_near (h : (Q,V) ∈ region) :
    ‖Q.2.1-Q.1‖ ∈ Icc (5-1/500) (5+1/500) ∧
    ‖Q.2.2-Q.1‖ ∈ Icc (5-1/500) (5+1/500) ∧
    ‖Q.2.2-Q.2.1‖ ∈ Icc (6-1/500) (6+1/500) := by
  obtain ⟨h₁,h₂,h₃⟩ := (component_bounds h).1
  rw [← lengths.1]
  have ha := close h₃ h₁
  have hb := close h₃ h₂
  rw [lengths.2.1,← lengths.1] at ha
  rw [lengths.2.2] at hb
  exact ⟨close h₂ h₁,ha,hb⟩

end ThreeBody.Release.Box
