import SampledTimes

/-! The chain rule for one physical coordinate at any clock velocity. -/
namespace Three.Sampled
noncomputable section
open RealPhase RealPhase.Data MvPolynomial Filter Topology Set
variable {n : ℕ} {I : Set ℝ} {p v : ℝ → Triple} {s t : ℝ} {m : Data} {c : Fin n → ℝ}

def rate (m : Data) (c : Fin n → ℝ) : Var n → Poly n
  | none => 1
  | some (i,j) => lift i (m.derivative (symbols j)) * C (c i)

def represents (m : Data) (c : Fin n → ℝ) (f g : Poly n) : Prop :=
  ∀ ⦃I p v⦄, m.CartesianMotion I p v → ∀ s t, t∈times I s c →
    HasDerivAt (fun u => watch p v s c u f) (watch p v s c t g) t

lemma variable_rate (m : Data) (c : Fin n → ℝ) (j : Var n) :
    represents m c (X j) (rate m c j) := by
  intro I p v a s t h
  rcases j with _|⟨i,k⟩
  · simp only [watch, point, eval_X, rate, map_one]
    exact hasDerivAt_id' t
  have w := a.project.chain (h i) (symbols k)
  have y : HasDerivAt (fun r => s+c i*r) (c i) t := by
    simpa using ((hasDerivAt_id' t).const_mul (c i)).const_add s
  have l : m.Valid (readings p v s c t i) :=
    ⟨a.apart _ (h i),a.center _ (h i),a.velocity _ (h i)⟩
  rw [rate,map_mul,watch,read i _ l,point,eval_C]
  simp only [watch, point, eval_X]
  exact w.comp t y

end
end Three.Sampled
