import ApsisViewFinal

/-! Rational substitutions, including arbitrary many polynomial tests. -/
namespace Three.ApsisPort
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler ApsisEnergy Filter Topology ApsisSheet ApsisView PhasePath
variable {m : Data} {t h k R a d u : ℝ} {I : Set ℝ} {p v : ℝ→Triple} {s : ℝ}
  {ℓ H A B X Y U W N L : V ℝ} {r b : Snapshot} {S T : Set Snapshot} {X₁ X₂ : ℝ→V ℝ} {g : ℝ→ℝ}


def triple (X : ℝ→V ℝ) := ∀ i,Regular fun s=>X s i

lemma const (X : V ℝ) : triple (fun _=>X) := fun i=>.const (X i)

lemma triple.add (x : triple X₁) (y : triple X₂) : triple (fun s=>X₁ s + X₂ s) :=
  fun i=>(x i).add (y i)

lemma triple.sub (x : triple X₁) (y : triple X₂) : triple (fun s=>X₁ s - X₂ s) :=
  fun i=>(x i).sub (y i)

lemma triple.scale (x : triple X₁) (y : Regular g) : triple (fun s=>g s • X₁ s) :=
  fun i=>y.mul (x i)

lemma triple.dot (x : triple X₁) (y : triple X₂) : Regular (fun s=>X₁ s ⋆₃ X₂ s) :=
  (((x 0).mul (y 0)).add ((x 1).mul (y 1))).add ((x 2).mul (y 2))

lemma triple.cross (x : triple X₁) (y : triple X₂) : triple (fun s=>X₁ s ×₃ X₂ s) := by
  intro i
  fin_cases i
  · exact ((x 1).mul (y 2)).sub ((x 2).mul (y 1))
  · exact ((x 2).mul (y 0)).sub ((x 0).mul (y 2))
  · exact ((x 0).mul (y 1)).sub ((x 1).mul (y 0))

lemma test {ι : Type} {z : ℝ→ι→ℝ} (k : ∀ i,Regular fun s=>z s i) (p : MvPolynomial ι ℝ) :
    Regular (fun s=>MvPolynomial.eval (z s) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact Regular.const c
  | add p q a b => simp only [map_add]; exact a.add b
  | mul_X p i a => simp only [map_mul,MvPolynomial.eval_X]; exact a.mul (k i)

end
end Three.ApsisPort
