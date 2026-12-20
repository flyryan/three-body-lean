import FamilyLocus

/-! Descent of a physical component to ordinary Cartesian equations.
The auxiliary family T need not be algebraically closed on energy. -/
namespace Three.RealPhase.Data.Family
noncomputable section
open Restriction
variable {m : Data} {S T : Set Snapshot} {h : ℝ} {ℓ : V ℝ}

def component (m : Data) (S T : Set Snapshot) : Prop :=
  cartEquations S∈(cartEquations T).minimalPrimes ∧ S=cartPiece (locus m T) (cartEquations S)

lemma descend (s : S ⊆ m.shell h ℓ) (t : T ⊆ m.shell h ℓ)
    (p : equationsOf S∈(equationsOf T).minimalPrimes) :
    cartEquations S∈(cartEquations T).minimalPrimes := by
  have c : cartEquations S=(equationsOf S).comap cartIn :=
    cart_comap (fun _ k => (s k).1)
  refine ⟨⟨(same_prime s).mpr p.1.1,?_⟩,?_⟩
  · rw [c,cart_comap (fun _ k => (t k).1)]
    exact Ideal.comap_mono p.1.2
  intro J r l
  have := r.1
  obtain ⟨Q,q,u⟩ := Ideal.exists_minimalPrimes_le r.2
  obtain ⟨P,f,w,_⟩ := piece_lift t q
  have z : P≤equationsOf S := by
    rintro a v _ ⟨x,k,rfl⟩
    apply energy_lift (f.1.2 (joint_le.mp (level_below t)).1)
      (s k).1 (s k).2.1 _ v
    rw [w]
    exact fun _ b => l (u b) _ k
  rw [c]
  exact (Ideal.comap_mono (f:=cartIn) (p.2 f.1 z)).trans (w.le.trans u)

lemma recover (s : S ⊆ m.shell h ℓ) (t : T ⊆ m.shell h ℓ)
    (c : m.algebraicOnEnergy h S) (p : equationsOf S∈(equationsOf T).minimalPrimes) :
    component m S T := by
  refine ⟨descend s t p,Set.Subset.antisymm ?_ ?_⟩
  · intro r k
    exact ⟨⟨(s k).1,p.1.2.trans (vanishes k)⟩,fun _ v => v _ k⟩
  intro r k
  have v := level t k.1
  exact (cartesian_exact (fun _ e => (s e).1) (fun _ e => (s e).2.1)
    (physical_closed s c) v.1).mpr ⟨v.2.1,k.2⟩

lemma inherits (t : T ⊆ m.shell h ℓ) (u : m.Persists T)
    (p : component m S T) : m.Persists S := by
  have j : cartEquations S∈(cartEquations (locus m T)).minimalPrimes :=
    by rw [cart t];exact p.1
  exact p.2.symm ▸ (persists_pieces (level t) (closed t)).mp (persists t u) _ j

end
end Three.RealPhase.Data.Family
