import FrameMoment

/-! A frame normal to the prescribed angular momentum and an initial
configuration at which the second radial impulse can be chosen freely. -/
namespace Three.RealPhase.Data.Frame
noncomputable section

structure Axes (ℓ : V ℝ) where
  i : V ℝ
  j : V ℝ
  hi : i≠0
  hj : j≠0
  ij : i ⋆₃ j=0
  il : i ⋆₃ ℓ=0
  jl : j ⋆₃ ℓ=0
  basis : ℓ≠0 → (i ×₃ j) ⋆₃ ℓ≠0

theorem axes (ℓ : V ℝ) : Nonempty (Axes ℓ) := by
  by_cases k : ℓ=0
  · subst ℓ
    have n (a : Fin 3) : (unit a : V ℝ)≠0 := by
      intro t
      have y := congrFun t a
      simp [unit] at y
    exact ⟨⟨unit 0,unit 1,n _,n _,by simp [unit],dot_zero _,dot_zero _,fun h => (h rfl).elim⟩⟩
  obtain ⟨i,h,p⟩ := perpendicular ℓ
  have b : (i ×₃ (ℓ ×₃ i)) ⋆₃ ℓ≠0 := by
    rw [double_cross,p,zero_smul,sub_zero,mul_dot]
    exact mul_ne_zero (norm_positive h).ne' (norm_positive k).ne'
  have n : ℓ ×₃ i≠0 := by
    intro t
    apply b
    rw [t,cross_zero,zero_dot]
  exact ⟨⟨i,ℓ ×₃ i,h,n,by rw [dot_comm,cross_dot_r],p,cross_dot_l _ _,fun _ => b⟩⟩

structure Accept (m : Data) (h : ℝ) (ℓ x y : V ℝ) (a b : ℝ) : Prop where
  area : det2 x y≠0
  room : m.cost (one ℓ x y a b) (two ℓ x y (one ℓ x y a b)) < h+m.G*m.m₁*m.m₂/len x

variable {m : Data} {h a b : ℝ} {ℓ x y : V ℝ} (k : Accept m h ℓ x y a b)
include k in
lemma Accept.nx : x≠0 := by
  intro u
  exact k.area (by simp [det2,u])
include k in
lemma Accept.ny : y≠0 := by
  intro u
  exact k.area (by simp [det2,u])
include k in
lemma Accept.nz : x+y≠0 := by
  intro u
  have c : x ×₃ y=0 := by
    have v := congrArg (fun z => x ×₃ z) u
    simpa only [cross_sum,cross_self,zero_add,cross_zero] using v
  have d := cross_sq x y
  rw [c,zero_dot] at d
  exact k.area d.symm

theorem feasible (m : Data) (h : ℝ) (A : Axes ℓ) :
    ∃ s : ℝ, Accept m h ℓ (s • A.i) A.j 0 0 := by
  let q := (A.j ⋆₃ A.j)⁻¹ • (ℓ ×₃ A.j)
  let v := m.cost 0 q-h
  let t := 1+|v|
  have higher : v<t := lt_of_le_of_lt (le_abs_self _) (lt_add_of_pos_left _ zero_lt_one)
  have ht : 0<t := add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)
  have hd : 0<len A.i := Real.sqrt_pos.mpr (norm_positive A.hi)
  have hg := mul_pos (mul_pos m.hG m.h₁) m.h₂
  let s := m.G*m.m₁*m.m₂/(t*len A.i)
  have hs : 0<s := div_pos hg (mul_pos ht hd)
  have eq : m.G*m.m₁*m.m₂/(s*len A.i)=t := by
    apply (div_eq_iff (mul_pos hs hd).ne').mpr
    exact (div_eq_iff (mul_pos ht hd).ne' |>.mp (rfl : m.G*m.m₁*m.m₂/(t*len A.i)=s)).trans
      (by ring)
  refine ⟨s,?_,?_⟩
  · rw [det2,mul_dot A.i A.j s,A.ij,mul_zero,zero_pow (by decide : 2≠0),sub_zero]
    exact mul_ne_zero (norm_positive (smul_ne_zero hs.ne' A.hi)).ne' (norm_positive A.hj).ne'
  rw [one_zero ℓ A.jl,two,cross_zero,sub_zero,length_scaled hs,eq,add_comm h]
  exact sub_lt_iff_lt_add.mp higher

end
end Three.RealPhase.Data.Frame
