import ExitReadRoots

/-! Ordinary projected accelerations yield the required differential identities. -/
namespace Three.ExitRead
noncomputable section
open Filter Topology Set ExitLift ExitGerm ExitRank ExitPartial ExitInitial ExitLowest 
variable {Z U V : ℝ → Edge → ℝ} {a b c : Edge → ℝ} {s t : ℝ} {f : MvPolynomial Edge ℝ}
  {m : RealPhase.Data} {v q w : RealPhase.Point} {δ g : ℝ} {D : E → E}


open RealPhase (Point Data)
open ExitLine ExitPlane

def tracking (m : Data) (v w q : Point) (g : ℝ) (P : ℝ → Edge → ℝ) : Prop :=
  ∀ i,∃ r : ℝ→ℝ,ExitGerm.along (fun s=>P s i) r ∧
    ExitGerm.along r (fun s=>2*g*cov w (PathForce.A m (ExitLine.line s v q)) i)

lemma transport (p : ∀ {f g : ℝ→ℝ}, ExitGerm.along f g → D (put f)=put g)
    (h : Scalene v) (d : δ≠0) (u : tracking m v w (offset m v δ) g U) :
    response k D time (rays v (offset m v δ)) (image U) m v w (offset m v δ) g := by
  intro j
  obtain ⟨r,l,t⟩:=u j
  rw [image,p l,p t,terms,normalized h m d,normalized h m d,normalized h m d]
  apply equals (g:=fun s=>summand m v w (offset m v δ) g s j .x +
    summand m v w (offset m v δ) g s j .y + summand m v w (offset m v δ) g s j .z)
  exact Eventually.of_forall fun s=>ExitLine.sum h m d w g s j

end
end Three.ExitRead
