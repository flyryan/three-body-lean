import LevelChartFinal

/-! One real polynomial in the eight chart readings suffices at each degree, for all real coefficients. -/
namespace Three.EveryLevel
noncomputable section
open RealPhase RealPhase.Data Filter Topology LevelChart
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r : Snapshot} {I : Set ℝ} {Q V₀ : ℝ → Triple} {s : ℝ}


open MvPolynomial

abbrev Form := MvPolynomial Symbols ℝ

def controls (m : Data) (h : ℝ) (ℓ : V ℝ) (r : Snapshot) (k : ℕ) :=
  ∀ f : Form, f.totalDegree ≤ k → fromSymbols f ∈ Trace.ideal m r →
    fromSymbols f ∈ equationsOf (m.shell h ℓ)

theorem degree (m : Data) (h : ℝ) (l : ℓ ≠ 0) (k : ℕ) :
    ∃ a : Phase, a ∉ equationsOf (m.shell h ℓ) ∧
      ∀ r ∈ m.shell h ℓ, observe (relative r) a ≠ 0 → controls m h ℓ r k := by
  classical
  let U := MvPolynomial.restrictTotalDegree Symbols ℝ k
  let b := Module.finBasis ℝ U
  let F := fun i => fromSymbols (b i).val
  obtain ⟨a,p,d⟩ := LevelList.common m h l F
  refine ⟨a,p,?_⟩
  intro z v e f t x
  let u : U := ⟨f,(MvPolynomial.mem_restrictTotalDegree _ k f).mpr t⟩
  have j : Window.blend sc F (fun i => b.repr u i) = fromSymbols f := by
    have y := congrArg U.subtype (b.sum_repr u)
    simp only [map_sum,map_smul,Submodule.subtype_apply, MvPolynomial.smul_eq_C_mul] at y
    have g := congrArg fromSymbols y
    simp only [map_sum,map_mul,fromSymbols,eval₂Hom_C] at g
    exact g
  rw [←j] at x ⊢
  exact (d z v e _).mp (fun i _ => x i)

theorem in_chart (m : Data) (h : ℝ) (l : ℓ ≠ 0) (k : ℕ) :
    ∃ F : Test, F ≠ 0 ∧ ∀ w, eval w F ≠ 0 →
      ∀ r, LevelChart.lift m h ℓ w r → controls m h ℓ r k := by
  obtain ⟨a,p,d⟩ := degree m h l k
  obtain ⟨F,q,g⟩ := LevelChart.projected p
  exact ⟨F,q,fun w z r v => d r v.1 (g w z r v)⟩

end
end Three.EveryLevel
