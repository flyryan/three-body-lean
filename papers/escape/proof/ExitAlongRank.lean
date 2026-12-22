import ExitAlongEvaluate

/-! From real derivatives on some late ray to the all-degree consequence. -/
namespace Three.ExitAlong
noncomputable section
open Filter Topology ExitAlphabet ExitGerm ExitFour ExitPrimitive ExitLift
variable {ι : Type} [Fintype ι] {p : ι → Expr} {l : Edge}
  {r : ℝ → Edge → ℝ} {z : ℝ → ι → ℝ} {a b : Edge → ℝ}


def rates (r : ℝ → Edge → ℝ) (a : Edge → ℝ) (p : ι → Expr) (z : ℝ → ι → ℝ) : Prop :=
  ∀ i,ExitGerm.along (fun s=>z s i) (fun s=>run idR s (r s) a (p i))

def free (z : ℝ → ι → ℝ) : Prop :=
  ∀ f : Tests ι,(∀ᶠ s in atTop, read idR s (z s) f=0) → f=0

theorem detect (q : Roots k time (ExitRead.image r) a b)
    (o : isolated l a) (u : same a b (ExitRead.image r)) (rank : spans l p)
    (v : rates r a p z) : free z := by
  obtain ⟨D,c,h⟩:=ExitGerm.extend
  have g (i) : D (vector z i)=run k time (ExitRead.image r) a (p i) := by
    rw [vector,h (v i),reading]
  have m:=ExitDetect.injective c q o u rank g
  intro f y
  apply m
  rw [map_zero,test]
  exact equals (g:=0) y

end
end Three.ExitAlong
