import AngularCuts

/-! With a fixed nonzero angular vector the only further invariant
hypersurfaces are energy components. A single real point eliminates
irreducible factors without real roots. -/
namespace Three.RealPhase.Data
noncomputable section
open Symmetry Polynomial

variable {m : Data} {P J : Ideal Phase} {ℓ : V ℝ} {h : ℝ}
lemma energy_C (m : Data) (a) : m.byEnergy (C a)=sc a := by
  rw [byEnergy,coe_eval₂RingHom,eval₂_C]
lemma energy_X (m : Data) : m.byEnergy X=m.H := by
  rw [byEnergy,coe_eval₂RingHom,eval₂_X]
lemma byEnergy_mem (m : Data) (F) : m.byEnergy F∈m.relation.range := by
  induction F using Polynomial.induction_on' with
  | add f g a b => rw [map_add];exact m.relation.range.add_mem a b
  | monomial n r =>
    rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow,m.energy_C,m.energy_X]
    exact m.relation.range.mul_mem (m.scalar_mem r) (m.relation.range.pow_mem m.energy_mem n)

theorem angular_level (p : P.IsPrime) (ht : P.height=4) (l : ℓ≠0)
    (a : ∀ i, m.L i-sc (ℓ i)∈P) :
    m.Invariant P ↔ ByEquation m.byEnergy P (m.angularLevel ℓ) := by
  refine (angular_support p l m).classify p (by simpa) (angular_le.mpr a)
    (m.angular_count ℓ) (m.angular_conserved ℓ) m.byEnergy_mem ?_ ?_ ?_
  · exact fun r => ⟨C r,by rw [m.energy_C,sub_self];exact Ideal.zero_mem _⟩
  · exact ⟨X,by rw [m.energy_X,sub_self];exact Ideal.zero_mem _⟩
  · intro i
    exact ⟨C (ℓ i),by rw [m.energy_C];exact Ideal.subset_span ⟨i,rfl⟩⟩

def joint (m : Data) (h : ℝ) (ℓ : V ℝ) : Ideal Phase :=
  Ideal.span (insert (m.H-sc h) (m.fixedVector ℓ))

lemma joint_eq (m : Data) (h ℓ) : m.joint h ℓ=m.angularLevel ℓ ⊔ level m.H h := by
  rw [joint,Ideal.span_insert,sup_comm];rfl
lemma joint_le : m.joint h ℓ≤P ↔ m.H-sc h∈P ∧ ∀ i, m.L i-sc (ℓ i)∈P := by
  rw [joint_eq,sup_le_iff,angular_le,level_le,and_comm]

lemma joint_stable (m : Data) (h ℓ) : m.Invariant (m.joint h ℓ) :=
  stable_level (Set.insert_subset (m.relation.range.sub_mem m.energy_mem (m.scalar_mem _))
    (m.angular_conserved ℓ))

lemma joint_invariant (k : P∈(m.joint h ℓ).minimalPrimes) : m.Invariant P :=
  stable_prime sc m.law (m.joint_stable h ℓ) k

/-- Ring-valued base points are used only in this univariate step. -/
lemma energy_factor (p : P.IsPrime) {φ : Phase →+* ℝ} (c : ∀ r, φ (sc r)=r)
    (atP : ∀ f∈P, φ f=0) {F : Polynomial ℝ} (nz : F≠0) (a : m.byEnergy F∈P) :
    m.H-sc (φ m.H)∈P ∧ m.byEnergy F∈level m.H (φ m.H) := by
  induction deg : F.natDegree using Nat.strong_induction_on generalizing F with
  | ind d ih =>
    have e : φ.comp m.byEnergy=evalRingHom (φ m.H) := by
      apply Polynomial.ringHom_ext
      · intro r;rw [RingHom.comp_apply,m.energy_C,c,coe_evalRingHom,eval_C]
      · rw [RingHom.comp_apply,m.energy_X,coe_evalRingHom,eval_X]
    have root : IsRoot F (φ m.H) := by
      change evalRingHom (φ m.H) F=0
      rw [←e];exact atP _ a
    obtain ⟨g,rfl⟩ := dvd_iff_isRoot.mpr root
    have ng : g≠0 := right_ne_zero_of_mul nz
    rw [map_mul,map_sub,m.energy_X,m.energy_C] at a ⊢
    refine ⟨?_,(level m.H _).mul_mem_right _ at_level⟩
    rcases p.mem_or_mem a with u|u
    · exact u
    · have lt : g.natDegree<d := by
        rw [natDegree_mul (X_sub_C_ne_zero _) ng,natDegree_X_sub_C] at deg
        omega
      exact (ih _ lt ng u rfl).1

theorem angular_point (p : P.IsPrime) (ht : P.height=4) (l : ℓ≠0)
    (a : ∀ i, m.L i-sc (ℓ i)∈P) {φ : Phase →+* ℝ} (c : ∀ r, φ (sc r)=r)
    (atP : ∀ f∈P, φ f=0) :
    m.Invariant P ↔ P∈(m.joint (φ m.H) ℓ).minimalPrimes := by
  refine ⟨fun st => ?_,joint_invariant⟩
  obtain ⟨F,nf,v,_,k⟩ := (angular_level p ht l a).mp st
  obtain ⟨e,b⟩ := energy_factor p c atP nf v
  refine ⟨⟨p,joint_le.mpr ⟨e,a⟩⟩,?_⟩
  intro I i sub
  apply k.2 _ sub
  have w : m.angularLevel ℓ ⊔ Ideal.span {m.byEnergy F}≤m.joint (φ m.H) ℓ := by
    rw [joint_eq]
    exact sup_le_sup_left (((level m.H (φ m.H)).span_singleton_le_iff_mem).mpr b) _
  exact ⟨i.1,w.trans i.2⟩

#print axioms angular_level
#print axioms angular_point
end
end Three.RealPhase.Data
