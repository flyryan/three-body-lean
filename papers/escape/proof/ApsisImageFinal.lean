import ApsisImageVariables

/-! The eccentricity image of any globally algebraic preserved family is real algebraic. -/
namespace Three.ApsisImage
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler ApsisEnergy Filter Topology ApsisSheet ApsisView MvPolynomial
variable {m : Data} {t h k R a d u : ℝ} {I : Set ℝ} {p v : ℝ→Triple} {s : ℝ}
  {ℓ H A B X Y U W N L : V ℝ} {r b : Snapshot} {S T : Set Snapshot} {D F G : V ℝ→ℝ} {R₁ R₂ : V ℝ→V ℝ} {E : Set (V ℝ)}


theorem algebraic (f : ApsisView.Frame m k H a B S) (i : T⊆S) (p : LineComplete.polynomial m T)
    (g : m.Persists T) : closed (readings k H T) := by
  intro A e
  have y : H ⋆₃ A=0:=e _ (form.dot H) (fun _ b=>perpendicular f i b)
  obtain ⟨N,u,n⟩:=admitted f A
  have j:=member f u n.ne'
  refine ⟨_,?_,(measured f y u n.ne').trans (ite_eq_left n)⟩
  apply (PhaseWhole.equations (S:=T) (fun r w=>f.physical r (i w))).mp p _ (f.physical _ j)
  intro q w
  apply (quotient.test (charts k N m a B H) q).transfer (form.den k N) e n.ne'
  intro X z d
  exact cart_iff.mp w _ (ApsisPort.both f i p g z u d)

end
end Three.ApsisImage
