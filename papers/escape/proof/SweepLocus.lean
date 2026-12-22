import SweepPropagation

/-! Taking a core preserves real realizability. No appeal to a real
Nullstellensatz, and no need for the zero set to be smooth. -/
namespace Three.RealPhase
noncomputable section
open Filter Set Topology Symmetry

namespace Sway
variable {D : Phase → Phase} {P : Ideal Phase}

theorem maintained (d : Law D) (a : ∀ r, D (sc r)=0) (h : Maintains D P) :
    Maintains D (Vanish (Zeros P)) := by
  intro f k x b
  obtain ⟨I,z,t,e,c⟩ := launch D b.1
  have hz : z 0∈Zeros P := e.symm ▸ b
  have r : ∀ᶠ u in 𝓝 (0:ℝ), u∈I := c.op.mem_nhds t
  have ev : (fun u => observe (z u) f) =ᶠ[𝓝 (0:ℝ)] (fun _ => (0:ℝ)) :=
    r.mono fun _ hu => vanish_iff (propagation d a h c t hu hz) f k
  have g := (c.chain d a t f).unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq ev)
  rwa [e] at g

theorem real_core (d : Law D) (a : ∀ r, D (sc r)=0) {X : Set State}
    (o : ∀ x∈X, regular x) : Vanish (Zeros (core d (Vanish X)))=core d (Vanish X) := by
  refine le_antisymm (maximal d ?_ (maintained d a (core_stable _ _)))
    (fun _ h _ b => b.2 _ h)
  intro f k x b
  exact k x ⟨o x b,fun _ j => core_le d (Vanish X) j x b⟩
end Sway

namespace Data
variable {D : Phase → Phase} {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}

theorem larger (s : S ⊆ m.shell h ℓ) (d : Law D) (a : ∀ r, D (sc r)=0)
    (j : m.joint h ℓ≤core d (equationsOf S)) (v : m.Invariant (core d (equationsOf S))) :
    ∃ T, S ⊆ T ∧ T ⊆ m.shell h ℓ ∧ m.Persists T ∧ equationsOf T=core d (equationsOf S) := by
  let P := core d (equationsOf S)
  let T := {r | m.Valid r ∧ P≤RingHom.ker (observe (relative r))}
  have g : ∀ r∈T, m.Valid r := fun _ k => k.1
  have u : S ⊆ T := fun r b =>
    ⟨(s b).1,fun _ k => core_le d (equationsOf S) k _ (Set.mem_image_of_mem relative b)⟩
  have e : Zeros P=relative '' T :=
    Frame.exact_locus g (fun _ k => ⟨fun l => ⟨k,l⟩,fun l => l.2⟩)
  have w : equationsOf T=P := by
    rw [equationsOf,←e]
    exact Sway.real_core d a (m.apart_set (fun _ b => (s b).1))
  exact ⟨T,u,fun _ b => (Frame.level_zero b.1).mp (j.trans b.2),
    (set_iff g (Frame.exact_vanish e)).mpr (w.symm ▸ (show m.Invariant P from v)),w⟩
end Data
end
end Three.RealPhase
