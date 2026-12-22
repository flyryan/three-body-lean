import SampledLetters

/-! A common polynomial derivative rule, independent of the launch and the time interval. -/
namespace Three.Sampled
noncomputable section
open RealPhase RealPhase.Data MvPolynomial Filter Topology Set
variable {n : ℕ} {I : Set ℝ} {p v : ℝ → Triple} {s t : ℝ} {m : Data} {c : Fin n → ℝ}

lemma represents.add {f g a b : Poly n} (u : represents m c f a)
    (w : represents m c g b) : represents m c (f+g) (a+b) := by
  intro I p v k s t h
  simp only [map_add]
  exact (u k s t h).add (w k s t h)

lemma represents.mul {f g a b : Poly n} (u : represents m c f a)
    (w : represents m c g b) : represents m c (f*g) (a*g+f*b) := by
  intro I p v k s t h
  simp only [map_add,map_mul]
  exact (u k s t h).mul (w k s t h)

lemma every (m : Data) (c : Fin n → ℝ) (f : Poly n) :
    ∃ g, represents m c f g := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0,?_⟩
    intro I p v k s t h
    simp only [watch,point,eval_C,map_zero]
    exact hasDerivAt_const _ _
  | add f g i j =>
    obtain ⟨a,e⟩ := i
    obtain ⟨b,l⟩ := j
    exact ⟨_,e.add l⟩
  | mul_X f i k =>
    obtain ⟨a,e⟩ := k
    exact ⟨_,e.mul (variable_rate m c i)⟩

def D (m : Data) (c : Fin n → ℝ) (f : Poly n) : Poly n :=
  Classical.choose (every m c f)

theorem follows (a : m.CartesianMotion I p v) (s : ℝ) (c : Fin n → ℝ) :
    JetPath.follows (D m c) (times I s c) (watch p v s c) :=
  fun t g f => Classical.choose_spec (every m c f) a s t g

end
end Three.Sampled
