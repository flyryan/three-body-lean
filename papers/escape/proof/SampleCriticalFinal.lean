import SampleCriticalCost

/-! One equation for the measurement at every global minimum. -/
namespace Three.SampleCritical
noncomputable section
open MvPolynomial Filter Topology SampleSwap
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι]


omit [Fintype ι] in
lemma constant_lift (φ : R →+* ℝ) (L : ℝ) (x : ι → ℝ) (f : MvPolynomial ι R) :
    eval₂Hom (read φ L) x (MvPolynomial.map Polynomial.C f) = eval₂Hom φ x f := by
  have h : (read φ L).comp Polynomial.C = φ := by ext; simp
  change eval₂ _ x _ = _
  rw [eval₂_map,h]
  rfl

theorem all_minima (f z : MvPolynomial ι R) :
    ∃ d : ℕ, 0<d ∧ ∃ q : Polynomial (Polynomial R), q.Monic ∧
      ∀ (φ : R →+* ℝ) (L : ℝ) (x : ι → ℝ),
        (∀ y, cost φ f d L x ≤ cost φ f d L y) →
        read (read φ L) (eval₂Hom φ x z) q = 0 := by
  let b := fun i => C (-Polynomial.X) * MvPolynomial.map Polynomial.C (pderiv i (f^2))
  let n := Finset.univ.sup fun i => (b i).totalDegree
  let d := n+1
  have hd : 0<d := Nat.succ_pos _
  have h : ∀ i, (b i).totalDegree < 2*d-1 := by
    intro i
    have e : (b i).totalDegree ≤ n :=
      Finset.le_sup (f:=fun j => (b j).totalDegree) (Finset.mem_univ i)
    dsimp only [d]; omega
  obtain ⟨q,hq,t⟩ := SampleFinite.eliminate h (MvPolynomial.map Polynomial.C z)
  refine ⟨d,hd,q,hq,?_⟩
  intro φ L x hx
  have w : ∀ i, x i ^ (2*d-1) = eval₂Hom (read φ L) x (b i) := by
    intro i
    dsimp only [b]
    rw [map_mul,eval₂Hom_C,map_neg,read_X,constant_lift]
    exact station φ f hd L x hx i
  have g := t (read φ L) x w
  rw [constant_lift] at g
  exact g

end
end Three.SampleCritical
