import RulerKinetic

/-! With the same position and spin, distinct velocities on the same rotating line differ exactly by reversal of the radial velocity. -/
namespace Three.Ruler
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot} {t : ℝ}


def component (X U : V ℝ) := 2*(X ⋆₃ U)/(X ⋆₃ X)
def reflection (m : Data) (q v : Triple) :=
  m.body (v.pair-component (x q.pair) (x v.pair) • q.pair)

lemma two {X U W : V ℝ} (n : X≠0) (b : X ×₃ U=X ×₃ W)
    (s : U ⋆₃ U=W ⋆₃ W) :
    W=U ∨ W=U-component X U • X := by
  have a := cross_sq X U
  rw [b,cross_sq,s,sub_right_inj,eq_comm] at a
  have e := congrArg (cross X) b
  rw [double_cross,double_cross] at e
  have z := (norm_positive n).ne'
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp a with h|h
  · left
    apply smul_right_injective _ z
    rw [h,sub_right_inj] at e
    exact e.symm
  right
  apply smul_right_injective _ z
  dsimp only
  rw [smul_sub,smul_smul,component,mul_div_cancel₀ _ z]
  rw [show X ⋆₃ W= -(X ⋆₃ U) by linarith,neg_smul] at e
  funext i
  have l := congrFun e i
  simp only [Pi.sub_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul] at l ⊢
  linear_combination l

lemma recognize {q v w : Triple} (a : (q,v)∈m.shell h ℓ) (b : (q,w)∈m.shell h ℓ)
    (u : Alike m (q,v) t) (z : Alike m (q,w) t) :
    w=v ∨ w=reflection m q v := by
  have r : x q.pair ×₃ x v.pair=x q.pair ×₃ x w.pair := (u.spin a).trans (z.spin b).symm
  have h₁ : y v.pair=t • x v.pair := u.vel
  have h₂ : y w.pair=t • x w.pair := z.vel
  have h₃ : y q.pair=t • x q.pair := u.pos
  rcases two (x_ne a.1) r (same_speed a b u z) with e|e
  · have g : y w.pair=y v.pair := by rw [h₂,e,h₁]
    have i : w.pair=v.pair := by
      funext j
      rcases j with j|j
      · exact congrFun e j
      exact congrFun g j
    exact Or.inl ((m.centered_body b.1.2.2).symm.trans
      ((congrArg m.body i).trans (m.centered_body a.1.2.2)))
  right
  rw [reflection]
  refine (m.centered_body b.1.2.2).symm.trans (congrArg m.body ?_)
  have l : y w.pair=y v.pair-component (x q.pair) (x v.pair) • y q.pair := by
    rw [h₂,e,smul_sub,h₁,h₃,smul_comm t]
  funext j
  rcases j with j|j
  · exact congrFun e j
  exact congrFun l j

theorem at_most_two (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (l : ℓ≠0) (a : Straight S) :
    ∀ q v w : Triple, (q,v)∈S → (q,w)∈S → w=v ∨ w=reflection m q v := by
  intro q v w i j
  obtain ⟨t,_,g⟩ := same s p u l a
  exact recognize (s i) (s j) (g _ i) (g _ j)

end
end Three.Ruler
