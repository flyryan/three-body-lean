module

public import ThreeBody.SpaceTurn

/-! # The entire nonzero Hopf fiber is one circle -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

lemma fiber_projector (u v : U) :
    Lt v (Q u) + ‖u‖^2 • v = (2*⟪u,v⟫) • u + (2*⟪J u,v⟫) • J u := by
  ext i
  fin_cases i <;> simp [Lt,Q,L,J,norm4,dot4] <;> ring

lemma fiber_span {u v : U} (hq : Q u = Q v) :
    ‖u‖^2 • v = ⟪u,v⟫ • u + ⟪J u,v⟫ • J u := by
  have hn : ‖u‖^2 = ‖v‖^2 := by rw [← Q_norm,← Q_norm,hq]
  have h := fiber_projector u v
  rw [hq,Lt_Q,← hn] at h
  apply (smul_right_injective U (by norm_num : (2:ℝ) ≠ 0))
  dsimp only
  rw [smul_add,← mul_smul,← mul_smul,← mul_smul]
  calc
    _ = ‖u‖^2 • v + ‖u‖^2 • v := by module
    _ = _ := h

theorem fiber_turn {u v : U} (hu : 0 < ‖u‖^2) (hq : Q u = Q v) :
    ∃ g : Turn, turn g u = v := by
  have he := fiber_span hq
  have hn : ‖v‖^2 = ‖u‖^2 := by rw [← Q_norm,← Q_norm,hq]
  have h : ‖u‖^2 * ‖u‖^2 = ⟪u,v⟫^2 + ⟪J u,v⟫^2 := by
    have hg := congrArg (fun x : U => ⟪x,v⟫) he
    simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hn] at hg
    rw [pow_two (⟪u,v⟫),pow_two (⟪J u,v⟫)]
    exact hg
  refine ⟨⟨⟪u,v⟫ / ‖u‖^2,⟪J u,v⟫ / ‖u‖^2,?_⟩,?_⟩
  · rw [div_pow,div_pow,← add_div,← h,← pow_two,div_self (pow_ne_zero _ hu.ne')]
  · rw [turn_apply]
    apply (smul_right_injective U hu.ne')
    dsimp only
    rw [smul_add,← mul_smul,← mul_smul,mul_div_cancel₀ _ hu.ne',mul_div_cancel₀ _ hu.ne',he]

lemma fiber_joint {u v w y : U} (hu : 0 < ‖u‖^2) (hq : Q u = Q v)
    (hw : ⟪J u,w⟫ = 0) (hy : ⟪J v,y⟫ = 0) (hp : P u w = P v y) :
    ∃ g : Turn, turn g u = v ∧ turn g w = y := by
  obtain ⟨g,hg⟩ := fiber_turn hu hq
  have hv : 0 < ‖v‖^2 := by rw [← hg,turn_norm]; exact hu
  refine ⟨g,hg,?_⟩
  calc
    turn g w = turn g ((2:ℝ) • Lt u (P u w)) := congrArg _ (canonical hu hw)
    _ = (2:ℝ) • Lt v (P v y) := by rw [map_smul,← turn_Lt,hg,hp]
    _ = y := (canonical hv hy).symm

end ThreeBody.Space
