import FrameCores

/-! The entire physical level has a prime vanishing ideal of height
four for all values, including zero energy and zero angular momentum. -/
namespace Three.RealPhase.Data.Frame
noncomputable section
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r : Snapshot}

lemma level_zero (k : m.Valid r) :
    m.joint h ℓ≤RingHom.ker (observe (relative r)) ↔ r∈m.shell h ℓ := by
  refine ⟨fun s => ?_,point_on⟩
  obtain ⟨a,b⟩ := joint_le.mp s
  rw [RingHom.mem_ker,map_sub,read_energy k,read_scalar k,sub_eq_zero] at a
  refine ⟨k,a,funext fun i => ?_⟩
  have t := b i
  rw [RingHom.mem_ker,map_sub,read_scalar k,sub_eq_zero] at t
  exact (congrFun (read_angular k) i).symm.trans t

lemma exact_locus {S : Set Snapshot} {I : Ideal Phase} (g : ∀ r∈S, m.Valid r)
    (e : ∀ r, m.Valid r → (I≤RingHom.ker (observe (relative r)) ↔ r∈S)) :
    Zeros I=relative '' S := by
  ext x
  constructor
  · intro k
    have ok : m.Valid (m.restore x) := by
      refine ⟨(m.body x.1).admissible.mp ?_,m.body_centered _,m.body_centered _⟩
      rw [m.body_pair]
      exact k.1
    refine ⟨m.restore x,(e _ ok).mp ?_,m.rel_restore _⟩
    rw [m.rel_restore]
    exact fun _ t => k.2 _ t
  · rintro ⟨r,a,rfl⟩
    exact ⟨r.1.admissible.mpr (g _ a).1,fun _ k => (e r (g _ a)).mpr a k⟩

lemma exact_vanish {S : Set Snapshot} {I : Ideal Phase} (e : Zeros I=relative '' S) :
    Zeros (equationsOf S)=relative '' S := by
  have sub : I≤Vanish (Zeros I) := by
    exact fun _ t _ k => k.2 _ t
  rw [equationsOf,←e]
  ext x
  exact ⟨fun k => ⟨k.1,fun _ t => k.2 _ (sub t)⟩,
    fun k => ⟨k.1,fun _ t => t x k⟩⟩

lemma full_reads (m : Data) (h : ℝ) (ℓ : V ℝ) : reads m (full m) (levelSet m h ℓ) := by
  intro F _ j Z d _ v _
  refine ⟨?_,?_,v 6,v 7⟩
  · funext i
    fin_cases i <;> [exact v 0;exact v 1;exact v 2]
  · funext i
    fin_cases i <;> [exact v 3;exact v 4;exact v 5]

end
end Three.RealPhase.Data.Frame

namespace Three.RealPhase.Data
noncomputable section
open Three.RealPhase.Data.Frame
variable (m : Data) (h : ℝ) (ℓ : V ℝ)

theorem shell_minimal : equationsOf (m.shell h ℓ)∈(m.joint h ℓ).minimalPrimes := by
  have a : levelSet m h ℓ ⊆ (equationsOf (m.shell h ℓ) : Set Phase) :=
    Ideal.span_le.mp (level_below (Set.Subset.refl _))
  obtain ⟨P,p,g⟩ := bound (Set.Subset.refl _) a (Set.Subset.refl _)
    (full_reads m h ℓ) (full_open m h ℓ)
  rwa [le_antisymm g (prime_on_shell p)]

theorem shell_locus : Zeros (m.joint h ℓ)=relative '' m.shell h ℓ :=
  exact_locus shell_valid (fun _ k => level_zero k)

theorem shell_real : (m.shell h ℓ).Nonempty ∧ m.Persists (m.shell h ℓ) ∧
    m.algebraicOnEnergy h (m.shell h ℓ) ∧ (cartEquations (m.shell h ℓ)).IsPrime ∧
      (cartEquations (m.shell h ℓ)).height=4 := by
  have g := m.shell_minimal h ℓ
  have := g.1.1
  have e := exact_vanish (m.shell_locus h ℓ)
  exact ⟨has_snapshot this,(set_iff shell_valid e).mpr (joint_invariant g),
    exact_on_energy shell_valid shell_h e,by rw [cart_comap shell_valid];infer_instance,
    (cartesian_count shell_valid).trans (shell_horizontal g).1⟩

#print axioms shell_minimal
#print axioms shell_real
end
end Three.RealPhase.Data
