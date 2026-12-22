import ExitMotionFinal

/-! The logarithmic chart represents the full localized phase algebra. -/
namespace Three.ExitEventually
noncomputable section
open RealPhase
open Filter Topology Set PathForce TailKernel TailChart TailFlight TailPair LaunchChart ExitPlane ExitMotion ExitSpeed RealPhase.Data
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {x : State} {I : Set ℝ} {z : ℝ → State} {P : Phase} {p u : ℝ → Triple}


lemma paired {y : ℝ → State} (j : TailPair.Join 0 y y)
    (a : ∀ᶠ t in atTop,Apart (y t).1) (P : Phase) :
    EndShift.pair 0 (fun t=>RealPhase.observe (y t) P) (fun t=>RealPhase.observe (y t) P) := by
  obtain ⟨F,rfl⟩:=RealPhase.onto P
  induction F using MvPolynomial.induction_on with
  | C x =>
    have r : (fun _ : ℝ=>x) =ᶠ[atTop]
        (fun t=>RealPhase.observe (y t) (fromSymbols (MvPolynomial.C x))) := by
      filter_upwards [a] with t h
      change x=sample (y t).1 (y t).2 (fromSymbols (MvPolynomial.C x))
      have b : fromSymbols (MvPolynomial.C x)=MvPolynomial.C (line x) :=
        MvPolynomial.eval₂Hom_C _ _ _
      rw [b,sample_eq h,at_C,value_line]
    exact TailPair.congr_pair (EndShift.pair.const 0 x) r r
  | add f g k w =>
    simp only [map_add]
    exact k.add w
  | mul_X f i k =>
    have e : fromSymbols (MvPolynomial.X i) = symbols i := MvPolynomial.eval₂Hom_X' _ _ _
    simp only [map_mul,e]
    exact k.mul (j.scalar_pair a a i)

end
end Three.ExitEventually
