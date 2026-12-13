module

public import ThreeBody.EdgeRange

/-! # Flat releases with three distinct labels are exactly the added sources -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {h d a b c k g : ℝ}

namespace Edge
open Metric Topology
variable {ι : Type*} {L : Filter ι} {s u : Triple} {X : Domain E M h}

open Hill Slice

def bend (A : Axes E) (a b r : ℝ) : Bodies E :=
  (0,a • A.u,a • A.u+(b • A.u+r • A.w))

lemma bend_distances (A : Axes E) (a b : ℝ) :
    distances (bend A a b 0) = (|a|,|b|,|a+b|) := by
  simp [bend,distances,leftGap,rightGap,norm_smul,A.hu,Real.norm_eq_abs,← add_smul]
  rw [← sub_smul,add_sub_cancel_left,norm_smul,A.hu,mul_one,Real.norm_eq_abs]

lemma bend_triangle (A : Axes E) (ha : a ≠ 0) (b : ℝ) (hr : 0 < r) :
    triangle (bend A a b r) := by
  simp only [triangle,Variational.independent,bend,leftGap,rightGap,sub_zero,
    add_sub_cancel_left,norm_add_sq_real,norm_smul,A.hu,A.hw,Real.norm_eq_abs,mul_one,
    inner_add_right,real_inner_smul_left,real_inner_smul_right,A.perp,
    real_inner_self_eq_norm_sq,sq_abs]
  linarith only [mul_pos (sq_pos_of_ne_zero ha) (sq_pos_of_pos hr)]

lemma collinear_form (A : Axes E) (ht : lineup Q) (ho : Sundman.ordinary Q) :
    ∃ a b : ℝ, a ≠ 0 ∧ distances (bend A a b 0) = distances Q := by
  obtain ⟨x,a,b,ha,hb⟩ := ht
  have hp : 0 < ‖leftGap Q‖ := ho.1
  rw [ha,norm_smul,Real.norm_eq_abs] at hp
  refine ⟨a*‖x‖,b*‖x‖,?_,?_⟩
  · rw [← abs_pos,abs_mul,abs_of_nonneg (norm_nonneg x)]
    exact hp
  rw [bend_distances,distances,← gap_sum,ha,hb,← add_smul,← add_mul]
  simp only [abs_mul,abs_of_nonneg (norm_nonneg x),norm_smul,Real.norm_eq_abs]

lemma limit_of_bent (A : Axes E) (hh : 0 < h) (ha : a ≠ 0)
    (ho : Sundman.ordinary (bend A a b 0)) (he : M.binding (bend A a b 0) = h) :
    distances (bend A a b 0) ∈ closure (releases E M h) := by
  let f := fun r => distances (bend A a b r)
  have hf : Continuous f := distances_cont.comp (by unfold bend;fun_prop)
  have hc := (hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hu : Tendsto (fun r => Hill.potential M (f r)/h) (𝓝[>] 0) (𝓝 1) := by
    have ht := ((potential_cont M (s := f 0) (Sundman.lengths ho)).tendsto.comp hc).div_const h
    change Hill.potential M (distances (bend A a b 0)) = h at he
    rwa [he,div_self hh.ne'] at ht
  have hw := hu.smul hc
  rw [one_smul] at hw
  apply isClosed_closure.mem_of_tendsto hw
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hz : genuine E (f r) := ⟨_,bend_triangle A ha b hr,rfl⟩
  exact subset_closure ⟨⟨_,normalized hh hz⟩,rfl⟩

omit [InnerProductSpace ℝ E] in
lemma ordinary_iff (Q : Bodies E) : Sundman.ordinary Q ↔ Hill.positive (distances Q) := by
  unfold Sundman.ordinary Gaps.regular
  rw [gap_sum]
  rfl

theorem all_starts (A : Axes E) (hh : 0 < h) (ho : Sundman.ordinary Q)
    (he : M.binding Q = h) : distances Q ∈ closure (releases E M h) := by
  by_cases hq : triangle Q
  · exact subset_closure ⟨⟨_,Q,hq,he,rfl⟩,rfl⟩
  obtain ⟨a,b,ha,hd⟩ := collinear_form A ((line_iff _).mpr hq) ho
  rw [← hd]
  apply limit_of_bent A hh ha
  · rwa [ordinary_iff,hd,← ordinary_iff]
  rw [(distances_eq.mp hd).binding M,he]

theorem all_sources [ProperSpace E] (A : Axes E) (M : Masses) (hh : 0 < h) :
    closure (releases E M h) =
      {s | ∃ Q : Bodies E, Sundman.ordinary Q ∧ M.binding Q = h ∧ distances Q = s} := by
  ext s
  constructor
  · rw [← sources A M hh]
    rintro ⟨x,rfl⟩
    exact ⟨_,(release_at hh x).2.1,(release_at hh x).2.2,(release_at hh x).1⟩
  rintro ⟨Q,ho,he,rfl⟩
  exact all_starts A hh ho he

end Edge

end ThreeBody.Release
