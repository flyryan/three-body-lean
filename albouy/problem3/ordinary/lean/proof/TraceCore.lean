import FreedomCase

/-! The vanishing ideal of one ordinary Newtonian arc is prime.
It equals the largest stable ideal inside the evaluation ideal at
any one time. The argument uses propagation and the chain rule. -/
namespace Three.RealPhase.Data.Trace
noncomputable section
open Symmetry Filter Set Topology
variable {m : Data} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {r : Snapshot}

def arc (I : Set ℝ) (p v : ℝ → Triple) : Set Snapshot := (fun t => (p t,v t)) '' I
def ideal (m : Data) (r : Snapshot) := core m.law (RingHom.ker (observe (relative r)))

lemma prime (m : Data) (r : Snapshot) : (ideal m r).IsPrime :=
  core_prime sc m.law (RingHom.ker_isPrime _)

lemma at_time (m : Data) (r : Snapshot) (f : Phase) :
    f∈ideal m r ↔ ∀ j : ℕ, observe (relative r) (m.derivative^[j] f)=0 := Iff.rfl

lemma holds (t : s∈I) : (p s,v s)∈arc I p v := Set.mem_image_of_mem (fun t => (p t,v t)) t

lemma on_arc {f : Phase} :
    f∈equationsOf (arc I p v) ↔ ∀ t∈I, observe (relative (p t,v t)) f=0 := by
  constructor
  · exact fun h _ j => h _ (Set.mem_image_of_mem _ (holds j))
  rintro h _ ⟨_,⟨t,u,rfl⟩,rfl⟩
  exact h t u

variable (c : m.CartesianMotion I p v)
include c
lemma valid : ∀ r∈arc I p v, m.Valid r := by
  rintro _ ⟨t,j,rfl⟩
  exact ⟨c.apart t j,c.center t j,c.velocity t j⟩

lemma stable : m.Invariant (equationsOf (arc I p v)) := by
  intro f h
  apply on_arc.mpr
  intro t j
  have a : ∀ᶠ u in 𝓝 t, u∈I := c.op.mem_nhds j
  have e : (fun u => observe (relative (p u,v u)) f) =ᶠ[𝓝 t] (fun _ => (0:ℝ)) :=
    a.mono fun u k => on_arc.mp h u k
  exact (c.project.chain j f).unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq e)

lemma at_level (j : s∈I) :
    arc I p v ⊆ m.shell (m.energy (p s) (v s)) (m.angular (p s) (v s)) := by
  rintro _ ⟨t,k,rfl⟩
  exact (m.shell_real _ _).2.1 c j k ⟨valid c _ (holds j),rfl,rfl⟩

theorem exact_ideal (j : s∈I) :
    equationsOf (arc I p v)=ideal m (p s,v s) := by
  apply le_antisymm
  · exact Symmetry.maximal m.law (fun f h => on_arc.mp h s j) (stable c)
  intro f h
  apply on_arc.mpr
  intro t k
  have u : m.Invariant (ideal m (p s,v s)) := core_stable _ _
  have z : relative (p s,v s)∈Zeros (ideal m (p s,v s)) :=
    ⟨c.project.ok s j,fun _ a => core_le _ _ a⟩
  exact (propagation u c.project j k z).2 f h

theorem arc_prime (j : s∈I) : (cartEquations (arc I p v)).IsPrime := by
  apply (same_prime (at_level c j)).mpr
  rw [exact_ideal c j]
  exact prime _ _

end
end Three.RealPhase.Data.Trace
