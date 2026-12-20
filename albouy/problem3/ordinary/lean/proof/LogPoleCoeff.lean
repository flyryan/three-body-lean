import LogPoleClear

/-! The polynomial ring of two velocities with coefficients in a prescribed position subring. -/
namespace Three.LogPole
noncomputable section
open ZPlane ZPlane.Body
variable {E : Type*} [Field E] {S : Subring E} {D : UV E → UV E}
  {u v x y a b t z : E} {p f : UV E}
open MvPolynomial


def charts (S : Subring E) : Subring (UV E) :=
  (MvPolynomial.map (σ:=Fin 2) S.subtype).range

lemma charts_noetherian (S : Subring E) [IsNoetherianRing S] : IsNoetherianRing (charts S) :=
  isNoetherianRing_of_surjective _ _ _ (RingHom.rangeRestrict_surjective _)

lemma coefficient (h : p∈charts S) (i) : p.coeff i∈S := by
  obtain ⟨q,rfl⟩ := h
  rw [coeff_map]
  exact (q.coeff i).property

lemma chart_C (h : x∈S) : (C x:UV E)∈charts S :=
  ⟨C ⟨x,h⟩,map_C _ _⟩

lemma chart_X (S : Subring E) (i : Fin 2) : X i∈charts S :=
  ⟨X i,map_X _ _⟩

lemma chart_of_coeff (k : ∀ i, p.coeff i∈S) : p∈charts S := by
  rw [MvPolynomial.as_sum p]
  apply Subring.sum_mem
  intro i _
  exact ⟨monomial i ⟨_,k i⟩,map_monomial _ _ _⟩

lemma chart_contains (T : Subring (UV E)) (h : ∀ x∈S, C x∈T) (k : ∀ i, X i∈T) :
    charts S ≤ T := by
  rintro _ ⟨p,rfl⟩
  induction p using MvPolynomial.induction_on with
  | C x => rw [map_C];exact h _ x.property
  | add p q i j => rw [map_add];exact T.add_mem i j
  | mul_X p i a => rw [map_mul,map_X];exact T.mul_mem a (k _)

end
end Three.LogPole
