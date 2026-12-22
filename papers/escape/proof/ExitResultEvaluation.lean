import ExitObservableFinal

/-! Evaluate a polynomial in the chosen readings after restoring the length units. -/
namespace Three.ExitResult
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ExitWave ExitSensor
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h u : Params → Track} {F G : XY → ℝ} {X Y : XY → Point} {P : Phase}
  {d : ℝ} {a : Label → Phase} {A B M N : Observe} {f : MvPolynomial Label ℝ}


def matchesAt (d : ℝ) (m : Data) (g : ℝ) (v q : Point)
    (A B M N : Observe) (a : Label → Phase) :=
  ∀ Q P, ExitImpulse.regular v Q →
    RealPhase.observe (d • Q,P) ∘ a = five m g v q A B M N Q P

lemma evaluate {ι : Type} {z : State} (p : Apart z.1) (a : ι → Phase)
    (f : MvPolynomial ι ℝ) :
    RealPhase.observe z (MvPolynomial.eval₂Hom sc a f) =
    MvPolynomial.eval (RealPhase.observe z ∘ a) f := by
  induction f using MvPolynomial.induction_on with
  | C x => rw [MvPolynomial.eval₂Hom_C,ExitForm.const_eval p,MvPolynomial.eval_C]
  | add f k r s => rw [map_add,map_add,r,s,map_add]
  | mul_X f i r =>
    rw [map_mul,map_mul,r,MvPolynomial.eval₂Hom_X',map_mul,MvPolynomial.eval_X]
    rfl

lemma readings (e : 0<d) (w : matchesAt d m g v q A B M N a) (f : MvPolynomial Label ℝ)
    {x y : Point} (p : ExitImpulse.regular v x) :
    RealPhase.observe (d • x,y) (MvPolynomial.eval₂Hom sc a f) =
      MvPolynomial.eval (five m g v q A B M N x y) f := by
  rw [evaluate (z:=(d • x,y)) (PathForce.apart_smul e.ne' p.apart), w x y p]

end
end Three.ExitResult
