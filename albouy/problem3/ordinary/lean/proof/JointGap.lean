import FifthExclusion

/-! The codimension gap persists for reducible sets. Each individual
minimal prime of the vanishing ideal has height four or at least six,
and the same dichotomy holds for the vanishing ideal itself. -/
namespace Three.RealPhase.Data
noncomputable section
open Set
variable {m : Data} {P I : Ideal Phase} {S : Set Snapshot} {h : ℝ} {ℓ : V ℝ}

theorem all_joint_primes (p : P.IsPrime) (ht : P.height≤5) (l : ℓ≠0)
    (a : m.joint h ℓ≤P) : m.Invariant P ↔ P∈(m.joint h ℓ).minimalPrimes := by
  refine ⟨?_,joint_invariant⟩
  intro st
  by_contra bad
  obtain ⟨_,v⟩ := below_or_fifth p ht l a st bad
  exact no_remaining v

theorem joint_component (l : ℓ≠0) (a : m.joint h ℓ≤I) (s : m.Invariant I)
    (p : P∈I.minimalPrimes) (t : P.height≤5) :
    P.height=4 ∧ P∈(m.joint h ℓ).minimalPrimes := by
  have r : m.Invariant P := stable_prime sc m.law s p
  have k := (all_joint_primes p.1.1 t l (a.trans p.1.2)).mp r
  exact ⟨any_joint_height l k,k⟩

theorem joint_gap (l : ℓ≠0) (a : m.joint h ℓ≤I) (s : m.Invariant I) :
    (I.height=4 ∧ ∃ P∈I.minimalPrimes, P∈(m.joint h ℓ).minimalPrimes) ∨ 6≤I.height := by
  by_cases w : ∃ P∈I.minimalPrimes, P.height≤5
  · obtain ⟨P,p,t⟩ := w
    have v := joint_component l a s p t
    refine Or.inl ⟨le_antisymm ((Ideal.height_mono p.1.2).trans v.1.le) ?_,P,p,v.2⟩
    rw [Ideal.height_eq_inf_minimalPrimes]
    exact le_iInf₂ (fun Q q => any_joint_lower q.1.1 l (a.trans q.1.2))
  right
  rw [Ideal.height_eq_inf_minimalPrimes]
  refine le_iInf₂ (fun Q q => ?_)
  have d : 5<Q.height := lt_of_not_ge (fun j => w ⟨Q,q,j⟩)
  rw [show (6:ℕ∞)=5+1 by norm_num]
  exact (ENat.add_one_le_iff (by simp)).mpr d

theorem all_joint_orbits (a : ∀ r∈S, m.Valid r)
    (alg : Zeros (equationsOf S)=relative '' S)
    (p : (equationsOf S).IsPrime) (ht : (equationsOf S).height≤5)
    (onH : ∀ r∈S, m.energy r.1 r.2=h) (onL : ∀ r∈S, m.angular r.1 r.2=ℓ)
    (l : ℓ≠0) :
    m.Persists S ↔ equationsOf S∈(m.joint h ℓ).minimalPrimes :=
  (set_iff a alg).trans (all_joint_primes p ht l
    (joint_le.mpr ⟨(fixed_H a).mpr onH,(fixed_L a).mpr onL⟩))

theorem orbit_component (a : ∀ r∈S, m.Valid r)
    (onH : ∀ r∈S, m.energy r.1 r.2=h) (onL : ∀ r∈S, m.angular r.1 r.2=ℓ)
    (l : ℓ≠0) (st : m.Persists S)
    (p : P∈(equationsOf S).minimalPrimes) (t : P.height≤5) :
    P.height=4 ∧ P∈(m.joint h ℓ).minimalPrimes :=
  joint_component l (joint_le.mpr ⟨(fixed_H a).mpr onH,(fixed_L a).mpr onL⟩)
    (invariant_set a st) p t

theorem orbit_gap (a : ∀ r∈S, m.Valid r)
    (onH : ∀ r∈S, m.energy r.1 r.2=h) (onL : ∀ r∈S, m.angular r.1 r.2=ℓ)
    (l : ℓ≠0) (st : m.Persists S) :
    ((equationsOf S).height=4 ∧
      ∃ P∈(equationsOf S).minimalPrimes, P∈(m.joint h ℓ).minimalPrimes) ∨
      6≤(equationsOf S).height :=
  joint_gap l (joint_le.mpr ⟨(fixed_H a).mpr onH,(fixed_L a).mpr onL⟩)
    (invariant_set a st)

theorem no_fifth_orbits (a : ∀ r∈S, m.Valid r)
    (onH : ∀ r∈S, m.energy r.1 r.2=h) (onL : ∀ r∈S, m.angular r.1 r.2=ℓ)
    (l : ℓ≠0) (st : m.Persists S) : (equationsOf S).height≠5 := by
  intro e
  rcases orbit_gap a onH onL l st with x|x
  · exact (by norm_num : (5:ℕ∞)≠4) (e.symm.trans x.1)
  rw [e] at x
  norm_num at x

#print axioms all_joint_primes
#print axioms orbit_component
#print axioms orbit_gap
#print axioms no_fifth_orbits
end
end Three.RealPhase.Data
