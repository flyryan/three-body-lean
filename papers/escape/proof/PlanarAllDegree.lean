import PlanarAllDerivatives

/-! One exceptional polynomial in six readings per degree suffices for all real coefficients. -/
namespace Three.PlanarAll
noncomputable section
open RealPhase RealPhase.Data Symmetry Window LevelList PlaneGap PlaneRead Filter Topology
variable {m : Data} {h : ℝ} {ℓ n : V ℝ} {A : Frame.Axes n} {f g : Phase} {r : Snapshot} {j d : ℕ} {ι : Type} {I : Set ℝ} {Q V₀ : ℝ → Triple} {s : ℝ}

open MvPolynomial

abbrev Form := MvPolynomial Symbols ℝ

def controls (m : Data) (h : ℝ) (ℓ n : V ℝ) (r : Snapshot) (k : ℕ) :=
  ∀ f : Form, f.totalDegree ≤ k → fromSymbols f ∈ Trace.ideal m r →
    fromSymbols f ∈ equationsOf (slice m h ℓ n)

theorem degree (m : Data) (h : ℝ) (l : compatible n ℓ) (k : ℕ) :
    ∃ a : Phase, a ∉ equationsOf (slice m h ℓ n) ∧
      ∀ r ∈ slice m h ℓ n, observe (relative r) a ≠ 0 → controls m h ℓ n r k := by
  classical
  let U := MvPolynomial.restrictTotalDegree Symbols ℝ k
  let b := Module.finBasis ℝ U
  let F := fun i => fromSymbols (b i).val
  obtain ⟨a,p,d⟩ := PlanarAll.common m h l F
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

theorem in_chart (m : Data) (h : ℝ) (l : compatible n ℓ) (A : Frame.Axes n) (k : ℕ) :
    ∃ F : Test, F ≠ 0 ∧ ∀ w, eval w F ≠ 0 →
      ∀ r, PlaneRead.lift m h ℓ A w r → controls m h ℓ n r k := by
  obtain ⟨a,p,d⟩ := degree m h l k
  obtain ⟨F,q,g⟩ := PlaneRead.projected l A p
  exact ⟨F,q,fun w z r v => d r v.1 (g w z r v)⟩

end
end Three.PlanarAll
