import SamplePointMinima

/-! An algebraic reading at some real solution, uniformly in the parameter specialization. -/
namespace Three.SamplePoint
noncomputable section
open MvPolynomial Filter Topology Set SampleCritical SampleSwap
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι]


theorem select [Nontrivial R] (f z : MvPolynomial ι R) :
    ∃ q : Polynomial R, q ≠ 0 ∧
      ∀ (φ : R →+* ℝ), (∃ x, eval₂Hom φ x f = 0) →
      ∃ x, eval₂Hom φ x f = 0 ∧ read φ (eval₂Hom φ x z) q = 0 := by
  obtain ⟨d,hd,p,hp,g⟩ := all_minima f z
  obtain ⟨q,hq,j⟩ := large hp.ne_zero
  refine ⟨q,hq,?_⟩
  rintro φ ⟨u,r⟩
  choose x hx hm using fun n : ℕ => minimize hd r (L:=(n:ℝ)) (by positivity)
  have k : IsCompact (cube u d) := isCompact_Icc
  obtain ⟨a,_,ψ,hψ,ha⟩ := k.tendsto_subseq hx
  have v : Tendsto (fun n => (ψ n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop
  refine ⟨a,exact_limit hd r (fun i => hm (ψ i) u) v ha,?_⟩
  exact j φ ((polynomial φ z).continuousAt.tendsto.comp ha) v
    (Eventually.of_forall fun i => g φ _ _ (hm (ψ i)))

end
end Three.SamplePoint
