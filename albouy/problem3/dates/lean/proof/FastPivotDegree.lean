import FastPivotList

/-! For each degree, the test is uniform over arbitrary real coefficients. -/
namespace Three.FastPivot
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data FastGrid FastHead MvPolynomial
variable {m : Data} {n : ℕ} {c : Fin n → ℝ} {S : Set Snapshot} {I : Set ℝ}
variable {t s : ℝ} {p v : ℝ → Triple} {F G P Q : Code n}

variable {ι : Type} {A : Finset ι} {f g : ι → Code n} {a : ι → ℝ} {x : ℝ → Block n}

def Controls (m : Data) (S : Set Snapshot) (c : Fin n → ℝ) (k : ℕ) (F : Code n) :=
  ∀ ⦃I : Set ℝ⦄ ⦃x : ℝ → Block n⦄, Runs m S c I x → IsOpen I →
    ∀ t ∈ I, value (x t) F ≠ 0 →
    ∀ f : Code n, f.totalDegree ≤ k → (∀ t ∈ I, value (x t) f = 0) → Vanishes S f

theorem degree (H : Region m S) (y : FastHead.Rigid m S c) (k : ℕ) :
    ∃ F : Code n, ¬Vanishes S F ∧ Controls m S c k F := by
  classical
  let U := MvPolynomial.restrictTotalDegree (Sampled.Var n) ℝ k
  let b := Module.finBasis ℝ U
  let T := fun i => (b i).val
  obtain ⟨F,h,w⟩ := pivot H y Finset.univ T
  refine ⟨F,h,?_⟩
  intro I x a o t j p f l z
  let u : U := ⟨f,(MvPolynomial.mem_restrictTotalDegree _ k f).mpr l⟩
  have e : combo Finset.univ T (fun i => b.repr u i) = f := by
    have d := congrArg U.subtype (b.sum_repr u)
    simp only [map_sum,map_smul,Submodule.subtype_apply,MvPolynomial.smul_eq_C_mul] at d
    exact d
  rw [←e] at z ⊢
  exact w a o t j p _ z

theorem covers (a : Runs m S c I x) (o : IsOpen I)
    (b : ∀ k, ∃ F, Controls m S c k F ∧ ∃ t ∈ I, value (x t) F ≠ 0) :
    Covers S I x := by
  intro f z
  obtain ⟨F,d,t,v,e⟩ := b f.totalDegree
  exact d a o t v e f le_rfl z

end
end Three.FastPivot
