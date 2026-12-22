import PhaseViewFinal

/-! Subtract a pure rotation to cancel an arbitrary change of a selected component. -/
namespace Three.PhaseCancel
noncomputable section
open ZPlane LogPole LinePole IsoRatio PhaseAxis PhaseView
variable {E : Type} [Field E] [CharZero E] {F W D : E → E}
  {X U Y V₀ : V E} {x y u v d s r z k : E} {i : Fin 3}
  {α β γ P Q : E} {c : ℝ →+* E} {e : ℝ}
  {w w' : E}


omit [CharZero E] in
theorem adjust {a : E} (l : Law W) (k : ∀ t,F t=0 → W t=0)
    (x₁ : W x=0) (y₁ : W y=0)
    (d : Law D) (h : ∀ t,F t=0 → D t=0)
    (x₂ : D x=0) (y₂ : D y=0) (u₂ : D u=0) (v₂ : D v=0) (j : D a≠0) :
    ∃ L, Law L ∧ (∀ t,F t=0 → L t=0) ∧ L x=0 ∧ L y=0 ∧
      L u=W u ∧ L v=W v ∧ L a=0 := by
  refine ⟨_,l.minus (d.scale (W a/D a)),?_,?_,?_,?_,?_,?_⟩
  · intro t p
    rw [h t p,k t p,mul_zero,sub_zero]
  · rw [x₁,x₂,mul_zero,sub_zero]
  · rw [y₁,y₂,mul_zero,sub_zero]
  · rw [u₂,mul_zero,sub_zero]
  · rw [v₂,mul_zero,sub_zero]
  rw [div_mul_cancel₀ _ j,sub_self]

end
end Three.PhaseCancel
