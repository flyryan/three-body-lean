import Rotation

/-! Two rotations at a prescribed nonzero angular vector leave all
rotation scalars unchanged. Scaling then frees its squared magnitude. -/
namespace Three.RealPhase.Data
noncomputable section
open Symmetry

def fixedVector (m : Data) (ℓ : V ℝ) : Set Phase := Set.range (fun i => m.L i-sc (ℓ i))
def angularLevel (m : Data) (ℓ : V ℝ) := Ideal.span (m.fixedVector ℓ)
def isotropic (m : Data) (f : Phase) := ∀ {i j D}, m.Rotation i j D → D f=0

variable {m : Data} {P J : Ideal Phase} {ℓ : V ℝ} {n : ℕ} {i j : Fin 3}

lemma angular_le : m.angularLevel ℓ≤J ↔ ∀ i, m.L i-sc (ℓ i)∈J :=
  Ideal.span_le.trans Set.range_subset_iff

lemma angular_count (m : Data) (ℓ : V ℝ) : (m.fixedVector ℓ).encard≤3 := by
  rw [fixedVector,←Set.image_univ]
  exact le_trans (Set.encard_image_le _ _) (by simp)

lemma angular_conserved (m : Data) (ℓ : V ℝ) : m.fixedVector ℓ⊆m.relation.range := by
  rintro a ⟨i,rfl⟩
  exact m.relation.range.sub_mem (m.angular_mem i) (m.scalar_mem _)

lemma norm_positive (l : ℓ≠0) : 0<ℓ ⋆₃ ℓ := by
  obtain ⟨i,h⟩ := exists_coord l
  have b := mul_self_pos.mpr h
  have a₀ := mul_self_nonneg (ℓ 0)
  have a₁ := mul_self_nonneg (ℓ 1)
  have a₂ := mul_self_nonneg (ℓ 2)
  unfold dot3
  fin_cases i
  · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg b a₁) a₂
  · exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos a₀ b) a₂
  · exact add_pos_of_nonneg_of_pos (add_nonneg a₀ a₁) b

lemma magnitude (a : ∀ i, m.L i-sc (ℓ i)∈J) : m.S-sc (ℓ ⋆₃ ℓ)∈J := by
  have b := J.add_mem (J.add_mem (square_mem (a 0)) (square_mem (a 1))) (square_mem (a 2))
  rw [←add_sub_add_comm,←add_sub_add_comm,←map_add,←map_add] at b
  exact b

lemma two_nonzero (p : P.IsPrime) (a : ∀ i, m.L i-sc (ℓ i)∈P)
    (v : ℓ j≠0) (i : Fin 3) : m.L i*m.L i+m.L j*m.L j∉P := by
  have b := P.add_mem (square_mem (a i)) (square_mem (a j))
  rw [←add_sub_add_comm,←map_add] at b
  exact level_out p (add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr v)).ne' b

lemma axes (j : Fin 3) : ∃ i k : Fin 3, i≠j ∧ k≠j ∧ k≠i := by
  fin_cases j
  · exact ⟨1,2,by decide⟩
  · exact ⟨0,2,by decide⟩
  · exact ⟨0,1,by decide⟩

lemma norm_fixed (m : Data) (r : ℝ) : m.isotropic (m.S-sc r) := by
  intro i j D d
  rw [d.change.law.sub,d.square,d.const,sub_zero]

lemma energy_fixed (m : Data) (h : ℝ) : m.isotropic (m.H-sc h) := by
  intro i j D d
  rw [d.change.law.sub,d.energy,d.const,sub_zero]

lemma two_rotations (p : P.IsPrime) (l : ℓ≠0) (a : ∀ i, m.L i-sc (ℓ i)∈J) (sub : J≤P)
    (next : ∀ P' J' : Ideal Phase, P'≤P → J'≤P' → P'.IsPrime →
      m.S-sc (ℓ ⋆₃ ℓ)∈J' → (∀ f∈J, m.isotropic f → f∈J') → m.Cuts n P' J') :
    m.Cuts (n+2) P J := by
  obtain ⟨j,v⟩ := exists_coord l
  obtain ⟨i,k,hi,hk,hki⟩ := axes j
  obtain ⟨D,t⟩ := m.rotate hi
  obtain ⟨E,s⟩ := m.rotate hk
  have angles (i) := sub (a i)
  have out := level_out p v (angles j)
  have b := two_nonzero p angles v
  have tr : Transverse D J := t.crosses (a i) (fun u => out (sub u)) (fun u => b i (sub u))
  refine .step t.change tr (a i) ?_ ?_
  · rwa [t.change.law.sub,t.const,sub_zero,t.angular.first]
  have ak := core_fixed t.change.law (show D (m.L k-sc (ℓ k))=0 by
    rw [t.change.law.sub,t.const,t.angular.rest k hki hk,sub_zero]) (a k)
  have inc := (core_le t.change.law J).trans sub
  have sk : Transverse E (core t.change.law J) := s.crosses ak (fun u => out (inc u)) (fun u => b k (inc u))
  refine .step s.change sk ak ?_ ?_
  · rw [s.change.law.sub,s.const,sub_zero,s.angular.first]
    exact fun u => out (core_le t.change.law P u)
  have fix (f) (u : f∈J) (h : m.isotropic f) :=
    core_fixed s.change.law (h s) (core_fixed t.change.law (h t) u)
  exact next _ _ ((core_le s.change.law _).trans (core_le t.change.law P))
    (core_mono _ (core_mono _ sub)) (core_prime sc _ (core_prime sc _ p))
    (fix _ (magnitude a) (m.norm_fixed _)) fix

theorem angular_support (p : P.IsPrime) (l : ℓ≠0) (m : Data) :
    m.Supports 3 P (m.angularLevel ℓ) := by
  intro J a sub
  apply two_rotations (n:=1) p l (angular_le.mp a) sub
  intro P' J' _ k q u _
  exact square_support q (norm_positive l).ne' (k u) J' (level_le.mpr u) k

#print axioms angular_support
end
end Three.RealPhase.Data
