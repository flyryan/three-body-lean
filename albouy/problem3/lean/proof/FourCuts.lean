import FourthChange

/-! The two rotations and the dilation fix the dimensionless
classical quantity. The fourth change is available when the value
of this quantity is transcendental over the mass ratios. -/
namespace Three.RealPhase.Data
noncomputable section
open Symmetry
variable {m : Data} {P J : Ideal Phase} {h : ℝ} {ℓ : V ℝ}

lemma number_mem (u : m.H-sc h∈J) (v : m.S-sc (ℓ ⋆₃ ℓ)∈J) :
    m.number-sc (m.parameter h ℓ)∈J := by
  have a := J.mul_mem_right m.S u
  have b := J.mul_mem_left (sc h) v
  have c := J.add_mem a b
  rw [sub_mul,mul_sub,sub_add_sub_cancel,←map_mul] at c
  rw [number,parameter,map_mul,←sub_mul]
  exact J.mul_mem_right _ c

theorem joint_support (p : P.IsPrime) (t : m.independent h ℓ) :
    m.Supports 4 P (m.joint h ℓ) := by
  obtain ⟨_,l⟩ := m.nonzero_independent t
  intro J a sub
  obtain ⟨H,L⟩ := joint_le.mp a
  apply two_rotations (n:=2) p l L sub
  intro P' J' _ k q v fixed
  have u := fixed _ H (m.energy_fixed _)
  obtain ⟨D,d⟩ := m.scaling
  have out := level_out q (norm_positive l).ne' (k v)
  refine .step d.change (d.positive_cut d.square v (fun w => out (k w))) v ?_ ?_
  · rw [d.change.law.sub,d.const,sub_zero,d.square]
    exact twice_out q out
  have z : D (m.number-sc (m.parameter h ℓ))=0 := by
    rw [d.change.law.sub,number,prodD d.change.law,d.product,d.const,d.const]
    ring
  exact number_cut t (core_prime sc d.change.law q)
    (core_fixed d.change.law z (number_mem u v))

lemma joint_agrees (p : P.IsPrime) (j : J<P) (a : m.joint h ℓ≤J) :
    Agrees m.relation.range P J := by
  obtain ⟨v,l⟩ := joint_le.mp a
  apply Reads.agrees (φ:=sc) j.le _ (fun r => Reads.exact_value r) ⟨h,v⟩ (fun i => ⟨ℓ i,l i⟩)
  intro x b
  have e : x=0 := Classical.byContradiction (fun n => scalar_out p n b)
  rw [e]
  exact Ideal.zero_mem _

lemma joint_count (m : Data) (h ℓ) :
    (insert (m.H-sc h) (m.fixedVector ℓ)).encard≤4 :=
  le_trans (Set.encard_insert_le _ _) (add_le_add_left (m.angular_count ℓ) _)

lemma joint_upper (a : P∈(m.joint h ℓ).minimalPrimes) : P.height≤4 := by
  let := phase_noetherian
  exact le_trans (Ideal.height_le_encard_of_mem_minimalPrimes_span a) (m.joint_count h ℓ)

lemma joint_lower (p : P.IsPrime) (t : m.independent h ℓ) (a : m.joint h ℓ≤P) : 4≤P.height := by
  simpa using ((joint_support p t) P a le_rfl).rank p le_rfl

theorem joint_height (t : m.independent h ℓ) (a : P∈(m.joint h ℓ).minimalPrimes) :
    P.height=4 := le_antisymm (joint_upper a) (joint_lower a.1.1 t a.1.2)

/-- Among primes of height at most five on the specified level, the
only invariant ones are components of the level itself. -/
theorem joint_classification (p : P.IsPrime) (ht : P.height≤5) (t : m.independent h ℓ)
    (a : m.joint h ℓ≤P) : m.Invariant P ↔ P∈(m.joint h ℓ).minimalPrimes := by
  refine ⟨?_,joint_invariant⟩
  intro st
  refine ⟨⟨p,a⟩,?_⟩
  intro I i sub
  by_contra bad
  have j := lt_of_le_not_ge sub bad
  exact (joint_support p t).independent p (by simpa) st i.1 i.2 j (joint_agrees p j i.2)

theorem no_fifth (p : P.IsPrime) (ht : P.height=5) (t : m.independent h ℓ)
    (a : m.joint h ℓ≤P) : ¬m.Invariant P := by
  intro st
  have u := joint_height t ((joint_classification p ht.le t a).mp st)
  exact (by norm_num : (5:ℕ∞)≠4) (ht.symm.trans u)

#print axioms joint_support
#print axioms joint_height
#print axioms joint_classification
#print axioms no_fifth
end
end Three.RealPhase.Data
