module

public import Tilt.Whole

/-! If the intrinsic angular momentum is zero, the invariable plane
is undefined. A genuine triangle still forces planar motion. -/
@[expose] public section
noncomputable section
namespace Tilt
open Set
open scoped Matrix

variable {M : System} {x y : Q ℝ} {n : V ℝ} {I : Set ℝ} {q v : ℝ → Q ℝ} {u : ℝ}

theorem System.in_plane (M : System) (x : Q ℝ) (n : V ℝ)
    (a : (x 0 - x 2) ⬝ᵥ n = 0) (b : (x 1 - x 2) ⬝ᵥ n = 0) :
    comp (M.centered x) n = 0 := by
  rw [sub_dotProduct] at a b
  have d (i : Idx) : x i ⬝ᵥ n = x 2 ⬝ᵥ n := by
    fin_cases i
    · exact sub_eq_zero.mp a
    · exact sub_eq_zero.mp b
    · rfl
  have e : M.center x ⬝ᵥ n = x 2 ⬝ᵥ n := by
    rw [System.center,smul_dotProduct,M.projection,System.axial_eq,smul_eq_mul]
    simp only [comp,d]
    rw [← add_mul,← add_mul,← System.total,inv_mul_cancel_left₀ M.total_pos.ne']
  funext i
  simp only [comp,System.centered,sub_dotProduct,e,d,sub_self,Pi.zero_apply]

theorem centered_normal (M : System) (x : Q ℝ) :
    comp (M.centered x) (plane x) = 0 :=
  M.in_plane _ _ (dot_self_cross _ _) (dot_cross_self _ _)

theorem affine_three {a b c : ℝ} (p : plane x ≠ 0) (h : a+b+c=0)
    (k : a • x 0 + b • x 1 + c • x 2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have e : a • (x 0-x 2) + b • (x 1-x 2) = 0 := by
    have t : c = -(a+b) := by linear_combination h
    rw [t,neg_smul,add_smul] at k
    rw [smul_sub,smul_sub,← k]
    abel
  have r := congrArg (fun v => v ⨯₃ (x 1 - x 2)) e
  simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,cross_self,
    smul_zero,add_zero,map_zero,LinearMap.zero_apply] at r
  have g := congrArg (fun v => (x 0-x 2) ⨯₃ v) e
  simp only [map_add,map_smul,cross_self,smul_zero,zero_add,map_zero] at g
  have u : a = 0 := (smul_eq_zero.mp r).resolve_right p
  have v : b = 0 := (smul_eq_zero.mp g).resolve_right p
  exact ⟨u,v,by simpa only [u,v,zero_add] using h⟩

theorem no_normal_velocity (M : System) (p : plane x ≠ 0) (inside : comp x n = 0)
    (hy : M.aggregate y = 0) (h : M.spin x y = 0) : comp y n = 0 := by
  have i (k) : x k ⬝ᵥ n = 0 := congrFun inside k
  have k := congrArg (fun v => v ⨯₃ n) h
  simp only [System.spin,System.aggregate,Fin.sum_univ_three,map_add,LinearMap.add_apply,
    map_smul,LinearMap.smul_apply,cross_cross_eq_smul_sub_smul,i,zero_smul,zero_sub,
    smul_neg,smul_smul,map_zero,LinearMap.zero_apply,← neg_add,neg_eq_zero] at k
  have d := M.projection y n
  rw [hy,zero_dotProduct,System.axial_eq] at d
  obtain ⟨a,b,c⟩ := affine_three p d.symm k
  funext j
  fin_cases j
  · exact (mul_eq_zero.mp a).resolve_left (M.mass_ne _)
  · exact (mul_eq_zero.mp b).resolve_left (M.mass_ne _)
  · exact (mul_eq_zero.mp c).resolve_left (M.mass_ne _)

theorem Physical.zero_spin (p : Physical M I q v) (hu : u ∈ I)
    (hn : plane (q u) ≠ 0) (hl : M.angular (q u) (v u) = 0) :
    Flat M I q v (plane (q u)) := by
  have f := centered_normal M (q u)
  exact p.flat hu f (no_normal_velocity M (by rw [M.plane_centered]; exact hn) f
    (M.balance (v u)) hl)

end Tilt
