import ExitReadFinal

/-! Ordinary derivatives of the reference correction. -/
namespace Three.ExitVariation
noncomputable section
open RealPhase (Point Data edgeAt edge_deriv)
open Filter Topology Set ExitLift ExitPlane ImpulseSieve ExitLine ExitRead 
variable {v w q x y : Point} {m : Data} {δ g s t : ℝ} {j : Edge}
  {G D : ℝ → Point} {f : MvPolynomial Edge ℝ}


def ODE (m : Data) (g : ℝ) (v q : Point) (G D : ℝ→Point) : Prop :=
  ∀ᶠ s in atTop, HasDerivAt G (D s) s ∧
    HasDerivAt D (g • PathForce.A m (line s v q)) s

def proj (w : Point) (G : ℝ → Point) (s : ℝ) := ExitPlane.slope w (G s)

lemma rates (w : Point) (j : Edge) (u : HasDerivAt G x s) :
    HasDerivAt (fun t=>proj w G t j) (ExitPlane.slope w x j) s := by
  have e:=edge_deriv (hasDerivAt_pi.mp u) j
  exact ((((e 0).const_mul (edgeAt w j 0)).add ((e 1).const_mul (edgeAt w j 1))).add
    ((e 2).const_mul (edgeAt w j 2))).const_mul 2

theorem project (h : ODE m g v q G D) (w : Point) : tracking m v w q g (proj w G) := by
  intro i
  refine ⟨fun t=>proj w D t i,h.mono (fun _ u=>rates w i u.1),?_⟩
  apply h.mono
  intro t e
  have k:=rates w i e.2
  rw [ExitPlane.slope,cov,PathForce.edge_smul,dot_mul,←mul_assoc] at k
  exact k

end
end Three.ExitVariation
