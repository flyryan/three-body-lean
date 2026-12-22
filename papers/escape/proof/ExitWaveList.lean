import ExitAlongFinal

/-! A finite sum over the three forces in fixed relative coordinates. -/
namespace Three.ExitWave
noncomputable section
open RealPhase ExitAlphabet ExitFour MvPolynomial
variable {v q w Y : Point} {m : Data} {i j l : Edge} {s t δ g : ℝ} {ε : Edge → ℝ}


abbrev Observe := Point →ₗ[ℝ] ℝ
abbrev Push := Point →ₗ[ℝ] Point

def tri {A : Type} [Add A] (f : Edge → A) := f .x+f .y+f .z

lemma tri_one {A : Type} [AddZeroClass A] (f : Edge → A) (i : Edge)
    (z : ∀ j,j≠i→f j=0) : tri f=f i := by
  cases i
  · simp [tri,z .y (by decide),z .z (by decide)]
  · simp [tri,z .x (by decide),z .z (by decide)]
  · simp [tri,z .x (by decide),z .y (by decide)]

lemma tri_order {A : Type} [AddCommSemigroup A] (f : Edge → A)
    {i j l : Edge} (u : i≠j) (v : i≠l) (w : j≠l) : tri f=f i+f j+f l := by
  cases i <;> cases j <;> cases l <;> first | contradiction | (unfold tri;ac_rfl)

structure ListData where
  a : Edge → Point
  b : Edge → Point
  d : Edge → Push
  e : Edge → Push
  f : Edge → Push

def step (p : ListData) (θ : Slot → ℝ) : Point :=
  tri fun i=>θ (i,0) • p.a i + θ (i,1) • p.b i

def change (p : ListData) (θ : Slot → ℝ) (Y : Point) : Point :=
  tri fun i=>θ (i,1) • p.d i Y + θ (i,2) • p.e i Y + θ (i,3) • p.f i Y

end
end Three.ExitWave
