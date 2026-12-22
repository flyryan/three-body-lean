import SampleRuleFinal

/-! Even an entire ideal is allowed if its ring is Noetherian. -/
namespace Three.SampleGraph
noncomputable section
open MvPolynomial Filter Topology Set SampleSwap SampleLimit SampleTerm
variable {ι κ : Type} {P : Test ι} {f : Signal ι}


theorem kernel {A : Type} [CommRing A] [IsNoetherianRing A] (J : Ideal A)
    (h : ℝ → ℝ → (ι → ℝ) → A →+* ℝ)
    (e : ∀ p, Term (fun s t x => h s t x p)) :
    SampleTerm.Rule (fun s t x => J ≤ RingHom.ker (h s t x)) := by
  obtain ⟨n,q,u⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian J)
  have v : Ideal.span (Set.range q)=J := u
  refine (SampleTerm.Rule.all (P:=fun (i:Fin n) s t x => h s t x (q i)=0)
    fun i => (e (q i)).eq (Term.const 0)).congr ?_
  intro s t x
  rw [←v,Ideal.span_le,Set.range_subset_iff]
  exact Iff.rfl

end
end Three.SampleGraph
