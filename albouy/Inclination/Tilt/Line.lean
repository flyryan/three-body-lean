module

public import Tilt.ZeroSpin

/-! If the triangle stays collinear, the side direction and its derivative
determine a plane containing the whole centered motion. -/
@[expose] public section
noncomputable section
namespace Tilt
open Set Filter Topology
open scoped Matrix

variable {M : System} {I : Set ℝ} {q v : ℝ → Q ℝ} {u : ℝ}

theorem parallel {x y : V ℝ} (n : x ≠ 0) (h : x ⨯₃ y = 0) : ∃ c : ℝ, y = c • x := by
  refine ⟨(x ⬝ᵥ x)⁻¹ * (x ⬝ᵥ y),?_⟩
  rw [← smul_smul,← dot_parallel h,inv_smul_smul₀ (dot_pos n).ne']

theorem normal_one (x : V ℝ) : ∃ n : V ℝ, n ≠ 0 ∧ x ⬝ᵥ n = 0 := by
  by_cases z : x 0 = 0
  · refine ⟨![1,0,0],fun e => ?_,by rw [Matrix.vec3_dotProduct]; simp only [Matrix.cons_val,z,zero_mul,mul_zero,zero_add]⟩
    exact one_ne_zero (congrFun e 0)
  refine ⟨![-x 1,x 0,0],fun e => z (congrFun e 1),?_⟩
  simp only [Matrix.vec3_dotProduct,Matrix.cons_val]
  ring

theorem normal_two {x : V ℝ} (nx : x ≠ 0) (y : V ℝ) :
    ∃ n : V ℝ, n ≠ 0 ∧ x ⬝ᵥ n = 0 ∧ y ⬝ᵥ n = 0 := by
  by_cases z : x ⨯₃ y = 0
  · obtain ⟨c,rfl⟩ := parallel nx z
    obtain ⟨n,nn,h⟩ := normal_one x
    exact ⟨n,nn,h,by rw [smul_dotProduct,h,smul_zero]⟩
  exact ⟨_,z,dot_self_cross x y,dot_cross_self x y⟩

theorem line_plane {x y a b : V ℝ} (nx : x ≠ 0)
    (h : x ⨯₃ y = 0) (d : a ⨯₃ y + x ⨯₃ b = 0) :
    ∃ n : V ℝ, n ≠ 0 ∧ x ⬝ᵥ n = 0 ∧ y ⬝ᵥ n = 0 ∧ a ⬝ᵥ n = 0 ∧ b ⬝ᵥ n = 0 := by
  obtain ⟨c,rfl⟩ := parallel nx h
  have g : x ⨯₃ (b - c • a) = 0 := by
    rw [map_sub,map_smul]
    rw [map_smul,← cross_anticomm x a,smul_neg,neg_add_eq_sub] at d
    exact d
  obtain ⟨s,r⟩ := parallel nx g
  obtain ⟨n,nn,xn,an⟩ := normal_two nx a
  refine ⟨n,nn,xn,by rw [smul_dotProduct,xn,smul_zero],an,?_⟩
  rw [sub_eq_iff_eq_add.mp r,add_dotProduct,smul_dotProduct,smul_dotProduct,xn,an,
    smul_zero,smul_zero,add_zero]

theorem Physical.line (p : Physical M I q v) (hu : u ∈ I)
    (h : ∀ᶠ t in 𝓝 u, plane (q t) = 0) : ∃ n, n ≠ 0 ∧ Flat M I q v n := by
  have d (i) := hasDerivAt_pi.mp (p.first _ hu) i
  have g := cross_deriv ((d 0).sub (d 2)) ((d 1).sub (d 2))
  have z : HasDerivAt (fun t => plane (q t)) 0 u :=
    (hasDerivAt_const u (0:V ℝ)).congr_of_eventuallyEq h
  have a : q u 0-q u 2 ≠ 0 := sub_ne_zero.mpr (p.apart u hu 0 2 (by decide))
  obtain ⟨n,nn,b,c,r,s⟩ := line_plane (a:=v u 0-v u 2) (b:=v u 1-v u 2)
    (y:=q u 1-q u 2) a h.self_of_nhds (g.unique z)
  exact ⟨n,nn,p.flat hu (M.in_plane _ _ b c) (M.in_plane _ _ r s)⟩

theorem Physical.degenerate (p : Physical M I q v) (nonempty : I.Nonempty)
    (no_angle : ∀ t ∈ I, M.angular (q t) (v t) = 0 ∨ plane (q t) = 0) :
    ∃ n, n ≠ 0 ∧ Flat M I q v n := by
  by_cases h : ∃ t ∈ I, plane (q t) ≠ 0
  · obtain ⟨t,ht,n⟩ := h
    exact ⟨_,n,p.zero_spin ht n ((no_angle t ht).resolve_right n)⟩
  obtain ⟨t,ht⟩ := nonempty
  apply p.line ht
  filter_upwards [p.open_time.mem_nhds ht] with w hw
  exact by_contra fun g => h ⟨w,hw,g⟩

end Tilt
