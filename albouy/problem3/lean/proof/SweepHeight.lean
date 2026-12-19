import FibreResult

/-! A one-parameter symmetry of a joint level can remove at most
one equation at height six. The proof uses an infinitesimal test
on intermediate primes rather than an orbit dimension formula. -/
namespace Three.RealPhase.Data
noncomputable section
open Symmetry
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {P Q J : Ideal Phase} {D : Phase → Phase}

structure Sweep (m : Data) (h : ℝ) (ℓ : V ℝ) (D : Phase → Phase) (P : Ideal Phase)
    : Prop where
  change : m.Change D
  level : m.joint h ℓ≤core change.law P
  rank : ∀ J : Ideal Phase, J.IsPrime → J≤P → ¬Maintains D J → Transverse D J

lemma ground (p : Q.IsPrime) (u : m.joint h ℓ≤Q) (t : Q.height≤4)
    (j : J.IsPrime) (b : m.joint h ℓ≤J) : Q≤J := by
  obtain ⟨U,v,w⟩ := Ideal.exists_minimalPrimes_le u
  obtain ⟨B,e,r⟩ := Ideal.exists_minimalPrimes_le b
  have a : U=Q := by
    have := v.1.1
    by_contra n
    have k := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne w n)
    rw [(shell_horizontal v).1] at k
    have z := k.trans t
    norm_num at z
  exact (a.symm.trans (joint_unique v e)).le.trans r

namespace Sweep
variable (s : m.Sweep h ℓ D P)
include s

lemma saturated (q : J.IsPrime) (u : core s.change.law P≤J) (l : J<P) :
    J≤core s.change.law P := by
  apply maximal s.change.law l.le
  by_contra n
  have g := strict sc s.change.law q l (s.rank J q l.le n)
  exact g.not_ge (maximal s.change.law u (core_stable _ _))

lemma count (p : P.IsPrime) (t : P.height=6) (n : ¬Maintains D P) :
    (core s.change.law P).height=5 := by
  let Q := core s.change.law P
  have q : Q.IsPrime := core_prime sc s.change.law p
  have r : Q<P := lt_of_le_not_ge (core_le _ _) fun k =>
    n (fun _ v => core_le _ P (core_stable s.change.law P _ (k v)))
  have b : Q.height≤5 := rank_step p q r (n:=5) (by norm_num;exact t.le)
  apply le_antisymm b
  by_contra e
  have o : Q.height≤4 := (ENat.lt_add_one_iff (by simp)).mp
    (show Q.height<4+1 by norm_num;exact lt_of_not_ge e)
  obtain ⟨f,k,w⟩ := Set.exists_of_ssubset (show (Q:Set Phase) ⊂ (P:Set Phase) from r)
  have z : (insert f (insert (m.H-sc h) (m.fixedVector ℓ))).encard<P.height := by
    apply lt_of_le_of_lt (le_trans (Set.encard_insert_le _ _)
      (add_le_add_left (m.joint_count h ℓ) _))
    rw [t];norm_num
  obtain ⟨J,j,l,v⟩ := lower_prime p z (Ideal.span_le.mpr
    (Set.insert_subset k (Ideal.span_le.mp (s.level.trans r.le))))
  have a : m.joint h ℓ≤J :=
    Ideal.span_le.mpr ((Set.subset_insert _ _).trans (Ideal.span_le.mp l))
  exact w ((s.saturated j (ground q s.level o j a) v)
    (l (Ideal.subset_span (Set.mem_insert _ _))))

theorem consequence (p : P.IsPrime) (t : P.height=6) (d : m.Invariant P)
    (n : ¬Maintains D P) :
    ℓ=0 ∧ ¬Horizontal (core s.change.law P) ∧
      m.Invariant (core s.change.law P) := by
  obtain ⟨_,v⟩ := s.change.bracket
  have k : m.Invariant (core s.change.law P) := preserve s.change.law d v
  have b := s.count p t n
  refine ⟨?_,?_,k⟩
  · by_contra l
    have a := joint_gap l s.level k
    rw [b] at a
    norm_num at a
  · intro x
    have a := horizontal_gap (core_prime sc _ p) x s.level k
    rw [b] at a
    norm_num at a

end Sweep
end
end Three.RealPhase.Data
