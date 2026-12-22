import TraceCore

/-! Recover the smallest persistent family on the physical energy
level, using a single initial state. All ordinary arcs through that
state have exactly the same algebraic equations. -/
namespace Three.RealPhase.Data.Trace
noncomputable section
open Symmetry
variable {m : Data} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {r : Snapshot}
  {h : ℝ} {ℓ : V ℝ}

def hull (m : Data) (r : Snapshot) : Set Snapshot :=
  {x | m.Valid x ∧ ideal m r≤RingHom.ker (observe (relative x))}

lemma seed (a : m.Valid r) : r∈hull m r := ⟨a,core_le _ _⟩

lemma zeros (m : Data) (r) : Zeros (ideal m r)=relative '' hull m r :=
  Frame.exact_locus (m:=m) (fun _ j => j.1) (fun _ k => ⟨fun t => ⟨k,t⟩,fun t => t.2⟩)

lemma persistent (m : Data) (r) : m.Persists (hull m r) := by
  rw [m.correspondence (S:=hull m r) (fun _ t => t.1),←zeros]
  exact propagation (core_stable m.law _)

lemma level (a : r∈m.shell h ℓ) : hull m r ⊆ m.shell h ℓ := by
  have h₀ : m.joint h ℓ≤ ideal m r :=
    Symmetry.maximal m.law (point_on a) (m.joint_stable h ℓ)
  exact fun _ j => (Frame.level_zero j.1).mp (h₀.trans j.2)

lemma closed (a : r∈m.shell h ℓ) : m.algebraicOnEnergy h (hull m r) :=
  (same_locus (level a)).mpr (Frame.exact_vanish (zeros m r))

lemma contains_arc (c : m.CartesianMotion I p v) (j : s∈I) :
    arc I p v ⊆ hull m (p s,v s) := by
  rintro _ ⟨t,k,rfl⟩
  exact persistent m _ c j k (seed (valid c _ (holds j)))

lemma equations (a : m.Valid r) : equationsOf (hull m r)=ideal m r := by
  apply le_antisymm
  · exact Symmetry.maximal m.law
      (fun _ g => g _ (Set.mem_image_of_mem _ (seed a)))
      (invariant_set (fun _ k => k.1) (persistent m r))
  rintro f k _ ⟨x,j,rfl⟩
  exact j.2 k

lemma cart_prime (a : r∈m.shell h ℓ) : (cartEquations (hull m r)).IsPrime :=
  (same_prime (level a)).mpr (by rw [equations a.1];exact prime _ _)

theorem smallest {S : Set Snapshot} (k : S ⊆ m.shell h ℓ)
    (d : m.algebraicOnEnergy h S) (u : m.Persists S) (a : r∈S) : hull m r ⊆ S := by
  have b : equationsOf S≤ ideal m r :=
    Symmetry.maximal m.law (fun _ g => g _ (Set.mem_image_of_mem _ a))
      (invariant_set (fun _ j => (k j).1) u)
  intro x j
  have g : relative x∈Zeros (equationsOf S) :=
    ⟨x.1.admissible.mpr j.1.1,fun _ t => j.2 (b t)⟩
  rw [physical_closed k d] at g
  obtain ⟨y,e,t⟩ := g
  have f := congrArg m.restore t
  rw [m.restore_rel (k e).1,m.restore_rel j.1] at f
  exact f ▸ e

theorem same_equations (c : m.CartesianMotion I p v) (j : s∈I) :
    cartEquations (arc I p v)=cartEquations (hull m (p s,v s)) ∧
    positionEquations (arc I p v)=positionEquations (hull m (p s,v s)) := by
  have a := valid c _ (holds j)
  have b : ∀ x∈hull m (p s,v s), m.Valid x := fun _ z => z.1
  rw [cart_comap (valid c),cart_comap b,Tilt.proj_eq (valid c),Tilt.proj_eq b,
    exact_ideal c j,equations a]
  exact ⟨rfl,rfl⟩

end
end Three.RealPhase.Data.Trace
