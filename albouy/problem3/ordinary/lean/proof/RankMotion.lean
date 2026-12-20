import FiniteCartesian

/-! Moving in momentum at fixed positions. This calculation also works
when the prescribed angular vector vanishes. -/
namespace Three.RealPhase.Data
noncomputable section
open Symmetry MvPolynomial
variable (m : Data) {P : Ideal Phase} {h : ℝ} {ℓ : V ℝ}

abbrev Xcol := edgeP .x
abbrev Ycol := edgeP .y
def normalXY := Xcol ×₃ Ycol
def errL (ℓ : V ℝ) := m.L-sc ∘ ℓ

lemma jShift (a b : V Phase) (ℓ : V ℝ) :
    m.impulse a b ∘ m.errL ℓ=Xcol ×₃ a + Ycol ×₃ b := by
  funext i
  change m.impulse a b (m.L i-sc (ℓ i))=_
  rw [(m.impulse_law a b).sub,m.impulse_const,sub_zero,m.impulse_L]

lemma fixed_col (a b) (e) : m.impulse a b ∘ edgeP e=0 := by
  rw [←position_edge];exact funext (sides_zero (m.impulse_law a b) (m.impulse_q a b) _)

lemma fixed_normal (a b) : m.impulse a b ∘ normalXY=0 := by
  rw [normalXY,dif_cross (m.impulse_law a b),Xcol,Ycol,m.fixed_col,m.fixed_col,
    zero_cross,cross_zero,add_zero]

lemma x_sq_unit : IsUnit (Xcol ⋆₃ Xcol) := by
  rw [Xcol,←root_square]
  exact (root_unit _).mul (root_unit _)

lemma x_sq_out (p : P.IsPrime) : Xcol ⋆₃ Xcol∉P :=
  fun k => p.ne_top (Ideal.eq_top_of_isUnit_mem P k x_sq_unit)

lemma release_h (p : P.IsPrime) (a : m.H-sc h∈P) :
    ∃ Q : Ideal Phase, Q.IsPrime ∧ Q<P ∧
      ∀ f∈P, m.impulse Xcol 0 f=0 → f∈Q := by
  let D := m.impulse Xcol 0
  have d : Law D := m.impulse_law _ _
  let z := edgeV .x ⋆₃ Xcol
  have dz : D z=m.c11*(Xcol ⋆₃ Xcol) := by
    rw [show z=_ from rfl,dif_dot d]
    change (m.impulse Xcol 0 ∘ edgeV .x) ⋆₃ Xcol+
      edgeV .x ⋆₃ (m.impulse Xcol 0 ∘ edgeP .x)=_
    rw [m.impulse_ve1,m.fixed_col,smul_zero,sub_zero,dot_zero,add_zero,mul_dot]
  have t : core d P<P := by
    by_cases v : z∈P
    · apply proper_core d v
      rw [dz]
      intro u
      exact x_sq_out p ((p.mem_or_mem u).resolve_left
        (scalar_out p (add_pos (inv_pos.mpr m.h₁) (inv_pos.mpr m.h₂)).ne'))
    apply proper_core d a
    change m.impulse Xcol 0 (m.H-sc h)∉P
    rw [m.impulse_H,dot_zero,add_zero]
    exact v
  exact ⟨_,core_prime sc d p,t,fun _ k b => core_fixed d b k⟩

lemma after_h (p : P.IsPrime) (k : m.joint h ℓ≤P) :
    ∃ Q : Ideal Phase, Q.IsPrime ∧ Q<P ∧
      (∀ i, m.errL ℓ i∈Q) ∧ ∀ c : domain, C c∈P → C c∈Q := by
  obtain ⟨a,b⟩ := joint_le.mp k
  obtain ⟨Q,q,u,r⟩ := m.release_h p a
  refine ⟨Q,q,u,?_,fun _ hc => r _ hc (derivVec_C _ _)⟩
  intro i
  have v := m.jShift Xcol 0 ℓ
  rw [cross_self,cross_zero,zero_add] at v
  exact r _ (b i) (congrFun v i)

lemma rank_step {Q : Ideal Phase} (p : P.IsPrime) (q : Q.IsPrime)
    (s : Q<P) {n : ℕ∞} (k : P.height≤n+1) : Q.height≤n := by
  have v := Ideal.height_add_one_le_of_lt_of_isPrime s
  exact (ENat.add_le_add_iff_right (by simp)).mp (v.trans k)

end
end Three.RealPhase.Data
