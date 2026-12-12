module

public import ThreeBody.Physical

/-!
# From three positive masses to a nonempty Euler problem

The polynomial is the tangential force balance with the two unnormalized
positive gaps x and 1-x. The intermediate value theorem gives an interior root.
-/
@[expose] public section
noncomputable section
open Set
open scoped RealInnerProductSpace
namespace ThreeBody

def balancePoly (p q s x : ℝ) :=
  (p*x+s)*x^2*(q+s*(1-x)^2) - (q*(1-x)+s)*(1-x)^2*(p+s*x^2)

lemma balance_root {p q s : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) :
    ∃ x ∈ Ioo (0:ℝ) 1, balancePoly p q s x = 0 := by
  have hc : Continuous (balancePoly p q s) := by unfold balancePoly; fun_prop
  have h0 : balancePoly p q s 0 < 0 := by
    simp [balancePoly]
    positivity
  have h1 : 0 < balancePoly p q s 1 := by
    simp [balancePoly]
    positivity
  obtain ⟨x,hx,hx0⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨h0.le,h1.le⟩)
  refine ⟨x,⟨hx.1.lt_of_ne ?_, hx.2.lt_of_ne ?_⟩,hx0⟩
  · rintro rfl
    exact h0.ne hx0
  · rintro rfl
    exact h1.ne' hx0

theorem exists_gaps {p q s k : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) (hk : 0 < k) :
    ∃ F : Gaps, F.p = p ∧ F.q = q ∧ F.s = s ∧ F.k = k := by
  obtain ⟨x,hx,hpoly⟩ := balance_root hp hq hs
  have hx0 := hx.1
  have hx1 := sub_pos.mpr hx.2
  let d := Real.sqrt (p*x^2 + q*(1-x)^2 + s)
  have hd : 0 < d := by unfold d; positivity
  have hd2 : d^2 = p*x^2 + q*(1-x)^2 + s := Real.sq_sqrt (by positivity)
  have ha := div_pos hx0 hd
  have hb := div_pos hx1 hd
  have hab : x/d + (1-x)/d = 1/d := by ring
  refine ⟨⟨p,q,s,k,x/d,(1-x)/d,hp,hq,hs,hk,ha,hb,?_,?_⟩,rfl,rfl,rfl,rfl⟩
  · rw [hab]
    field_simp
    linarith only [hd2]
  · rw [hab]
    field_simp
    unfold balancePoly at hpoly
    linarith only [hpoly]

structure Masses where
  m₁ : ℝ
  m₂ : ℝ
  m₃ : ℝ
  G : ℝ
  h₁ : 0 < m₁
  h₂ : 0 < m₂
  h₃ : 0 < m₃
  grav : 0 < G

namespace Masses
variable (M : Masses)
def total := M.m₁ + M.m₂ + M.m₃
lemma total_pos : 0 < M.total := add_pos (add_pos M.h₁ M.h₂) M.h₃

def Represents (F : Gaps) :=
  F.p = M.m₁*M.m₂/M.total ∧ F.q = M.m₂*M.m₃/M.total ∧
  F.s = M.m₁*M.m₃/M.total ∧ F.k = M.G*M.total

theorem exists_euler : ∃ F, M.Represents F :=
  exists_gaps (div_pos (mul_pos M.h₁ M.h₂) M.total_pos)
    (div_pos (mul_pos M.h₂ M.h₃) M.total_pos) (div_pos (mul_pos M.h₁ M.h₃) M.total_pos)
    (mul_pos M.grav M.total_pos)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem potential {F : Gaps} (h : M.Represents F) (x y z : E) :
    F.potential (y-x) (z-y) = M.G*M.m₁*M.m₂/‖y-x‖ + M.G*M.m₂*M.m₃/‖z-y‖ +
      M.G*M.m₁*M.m₃/‖z-x‖ := by
  obtain ⟨hp,hq,hs,hk⟩ := h
  rw [Gaps.potential, show y-x+(z-y) = z-x by abel, hp,hq,hs,hk]
  have H (a b : ℝ) : M.G*M.total*(a*b/M.total) = M.G*a*b := by
    have := M.total_pos
    field_simp
  rw [H,H,H]

theorem inertia {F : Gaps} (h : M.Represents F) (x y z : E) :
    F.metric (y-x) (z-y) + ‖M.m₁ • x + M.m₂ • y + M.m₃ • z‖^2/M.total =
      M.m₁*‖x‖^2 + M.m₂*‖y‖^2 + M.m₃*‖z‖^2 := by
  obtain ⟨hp,hq,hs,_⟩ := h
  rw [Gaps.metric,show y-x+(z-y) = z-x by abel,hp,hq,hs]
  simp only [norm_sub_sq_real, norm_add_sq_real, inner_add_left, real_inner_smul_left,
    real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_comm x y, real_inner_comm y z, real_inner_comm x z]
  have := M.total_pos
  field_simp
  unfold total
  ring

theorem every_mass (T : ℝ) (ht : 0 < T) {e n : E} (he : ‖e‖ = 1)
    (hn : ‖n‖ = 1) (hen : ⟪e,n⟫ = 0) :
    ∃ F : Gaps, M.Represents F ∧
    (F.Least 0 T (F.line (radius F.frame.U) (speed F.frame.U) e) ↔
      8*F.frame.L ≤ 9*F.frame.U) := by
  obtain ⟨F,hF⟩ := M.exists_euler
  exact ⟨F,hF,F.parabolic_criterion ht he hn hen⟩

end Masses
end ThreeBody
