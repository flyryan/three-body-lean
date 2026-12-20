import GramWitness

/-! One equation can cover arbitrarily many components because the
physical joint level is prime. No purity or closedness is assumed. -/
namespace Three.RealPhase.Data.Shape
noncomputable section
open Restriction MvPolynomial
variable {m : Data} {ℓ : V ℝ} {h : ℝ} {S : Set Snapshot} {Q : Ideal CartesianRing}

lemma persists (s : S ⊆ m.shell h ℓ) (u : m.Persists S)
    (q : Q∈(cartEquations S).minimalPrimes) : m.Persists (cartPiece S Q) := by
  obtain ⟨P,p,_,w⟩ := piece_lift s q
  rw [←w]
  have t : m.Invariant P :=
    stable_prime sc m.law (invariant_set (fun _ k => (s k).1) u) p
  intro I x v c a b i j g
  have e := RealPhase.propagation t c.project i j
    ⟨c.project.ok a i,fun _ f => g.2 f⟩
  exact ⟨u c i j g.1,fun _ f => e.2 _ f⟩

lemma combine (s : S ⊆ m.shell h ℓ)
    (w : Finset (Ideal CartesianRing))
    (b : ∀ Q∈w, extra m h ℓ (cartPiece S Q)) :
    ∃ f : Phase, f∈Shape.ring ∧ f∉equationsOf (m.shell h ℓ) ∧
      ∀ Q∈w, f∈equationsOf (cartPiece S Q) := by
  classical
  have j := (same_prime (Set.Subset.refl (m.shell h ℓ))).mp (m.shell_real h ℓ).2.2.2.1
  induction w using Finset.induction_on with
  | empty => exact ⟨1,Shape.ring.one_mem,j.one_notMem,by simp⟩
  | @insert Q w _ ih =>
    have c := (criterion (cartPiece_sub s Q)).mp (b _ (Finset.mem_insert_self _ _))
    unfold Symmetry.Agrees at c
    push Not at c
    obtain ⟨x,a,k,n⟩ := c
    obtain ⟨y,d,t,l⟩ := ih (fun _ i => b _ (Finset.mem_insert_of_mem i))
    refine ⟨x*y,Shape.ring.mul_mem a d,j.mul_notMem n t,?_⟩
    intro R r
    rcases Finset.mem_insert.mp r with rfl|i
    · exact Ideal.mul_mem_right _ _ k
    exact Ideal.mul_mem_left _ _ (l _ i)

theorem union (s : S ⊆ m.shell h ℓ) :
    extra m h ℓ S ↔ ∀ Q∈(cartEquations S).minimalPrimes, extra m h ℓ (cartPiece S Q) := by
  classical
  refine ⟨fun v _ _ => mono (fun _ k => k.1) v,?_⟩
  intro b
  have w := Ideal.finite_minimalPrimes_of_isNoetherianRing _ (cartEquations S)
  obtain ⟨x,d,n,l⟩ := combine s w.toFinset (fun _ k => b _ (w.mem_toFinset.mp k))
  apply (criterion s).mpr
  intro g
  apply n
  apply g x d
  rintro _ ⟨r,k,rfl⟩
  obtain ⟨Q,q,y⟩ := cartPiece_cover k
  exact l Q (w.mem_toFinset.mpr q) _ (Set.mem_image_of_mem _ y)

#print axioms union
end
end Three.RealPhase.Data.Shape
