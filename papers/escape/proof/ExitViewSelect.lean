import ExitWaveFinal

/-! A projection sees only the chosen column and kills that column's diagonal input. -/
namespace Three.ExitView
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave
variable {v q w Y : Point} {m : Data} {i j l : Edge} {s t δ g : ℝ} {ε : Edge → ℝ} {p : ListData} {L M N : Observe} {u e f : Edge}


def picks (p : ListData) (u : Edge) (M : Observe) : Prop :=
  (∀ i,i≠u→∀ j,M (p.d i (p.a j))=0) ∧ M (p.d u (p.a u))=0

def total (p : ListData) (u : Edge) (M : Observe) :=
  tri fun j=> M (p.d u (p.a j))

def test (p : ListData) (L M N : Observe) : Fin 3 → Expr :=
  ![first p L,second p M,second p N]

lemma picks.row (h : picks p u M) (ε : Edge → ℝ) :
    pulse ε (second p M)=
      -(1-ε u)*tri (fun j=>ε j*M (p.d u (p.a j))) := by
  rw [ExitWave.two,tri_one _ u,neg_mul]
  intro i d
  simp [tri,h.1 i d]

end
end Three.ExitView
