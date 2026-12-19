import CurveAuxiliary

/-! When a polynomial changes sign, a zero can be found off any finite list of lines. -/
namespace Three.Curve
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Incidence MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}
  {Q : Ideal CartesianRing} {d : ℕ} {W : Set (V ℝ)}


def step (x z : V ℝ) (t : ℝ) := (1-t) • x+t • z

lemma segment (x z : V ℝ) (F : Normals) :
    Continuous (fun t : ℝ => eval (step x z t) F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp only [eval_C];exact continuous_const
  | add f g k j => simp only [map_add];exact k.add j
  | mul_X f i k =>
    simp only [map_mul,eval_X]
    apply k.mul
    simp only [step,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    fun_prop

lemma root {x z : V ℝ} (s : (eval x F<0 ∧ 0≤eval z F) ∨ (0<eval x F ∧ eval z F≤0)) :
    ∃ t : ℝ, t≠0 ∧ eval (step x z t) F=0 := by
  let g := fun t : ℝ => eval (step x z t) F
  have a : g 0=eval x F := by simp [g,step]
  have b : g 1=eval z F := by simp [g,step]
  have d : 0∈g '' Set.Icc 0 1 := by
    rcases s with k|k
    · exact intermediate_value_Icc zero_le_one (segment x z F).continuousOn
        (show 0∈Set.Icc (g 0) (g 1) by rw [a,b];exact ⟨k.1.le,k.2⟩)
    exact intermediate_value_Icc' zero_le_one (segment x z F).continuousOn
      (show 0∈Set.Icc (g 1) (g 0) by rw [a,b];exact ⟨k.2,k.1.le⟩)
  obtain ⟨t,_,e⟩ := d
  refine ⟨t,?_,e⟩
  rintro rfl
  rw [a] at e
  exact s.elim (fun k => k.1.ne e) (fun k => k.1.ne' e)

end
end Three.Curve
