import ExitObservableColumn

/-! All five scalar readings can be expressed in the phase ring. -/
namespace Three.ExitObservable
noncomputable section
open RealPhase ExitWave ExitPlane ExitLine ExitKernel ExitAngle ExitImpulse ExitSensor ExitColumn ExitForm
variable {v b q : Point} {m : Data} {d s t δ g : ℝ} {f k : Point → Point → ℝ}
  {M : Observe} {i : Edge}


theorem measured (e : 0<d) (m : Data) (v q : Point) (g : ℝ) (M : Observe) :
    Rep d v (shot m g v q M) := by
  have a := (common e v).mul ((ExitForm.vel e v M).sub (ExitForm.const e v (M v)))
  have b := (a.sub (field e m v g M)).mul (ExitForm.const e v (product v q)⁻¹)
  apply b.congr
  intro x y _
  simp only [shot,ExitDirection.remainder,one_smul,map_sub,div_eq_mul_inv]
  ring

lemma entry (e : 0<d) (m : Data) (v q : Point) (g : ℝ) (A B M N : Observe) (i : Label) :
    Rep d v (fun x y=>five m g v q A B M N x y i) := by
  rcases i with _|(_|j)
  · exact ExitForm.pos e v A
  · exact ExitForm.pos e v B
  fin_cases j
  · exact ExitForm.pos e v (ExitColumn.height v q)
  · exact measured e m v q g M
  · exact measured e m v q g N

theorem represent (e : 0<d) (m : Data) (v q : Point) (g : ℝ) (A B M N : Observe) :
    ∃ z : Label → Phase, ∀ Q P, ExitImpulse.regular v Q →
      RealPhase.observe (d • Q,P) ∘ z = five m g v q A B M N Q P := by
  choose z r using entry e m v q g A B M N
  exact ⟨z,fun Q P u=>funext fun i=>r i Q P u⟩

end
end Three.ExitObservable
