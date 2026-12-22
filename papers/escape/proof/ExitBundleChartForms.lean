import ExitBundleFinal

/-! Represent the paired readings by phase elements on the regular chart. -/
namespace Three.ExitBundleChart
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight ExitFamily ExitExchange ExitParameters ExitResponse ExitSensor ExitBoundary ExitPaired
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}
  {α : Type} {l : Filter α} {u t₀ : α → ℝ}
  {ι : Type} {A B L : Observe} {M N : ι → Observe} {d : ℝ}


lemma entry (e : 0<d) (m : Data) (v q : Point) (g : ℝ) (A B : Observe)
    (M N : ι → Observe) (i : Labels ι) :
    ExitForm.Rep d v (fun x y=>ExitPaired.frame m g v q A B M N x y i) := by
  rcases i with _|(_|(_|i))
  · exact ExitForm.pos e v A
  · exact ExitForm.pos e v B
  · exact ExitForm.pos e v (ExitColumn.height v q)
  · exact (ExitObservable.measured e m v q g (M i)).add
      ((ExitForm.pos e v A).mul (ExitObservable.measured e m v q g (ExitPaired.normal v (N i))))

theorem represent (e : 0<d) (m : Data) (v q : Point) (g : ℝ) (A B : Observe)
    (M N : ι → Observe) :
    ∃ z : Labels ι → Phase, ∀ Q P, ExitImpulse.regular v Q →
      RealPhase.observe (d • Q,P) ∘ z = ExitPaired.frame m g v q A B M N Q P := by
  choose z r using entry e m v q g A B M N
  exact ⟨z,fun Q P u=>funext fun i=>r i Q P u⟩

end
end Three.ExitBundleChart
