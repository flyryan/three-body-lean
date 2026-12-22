import OutwardExample
import FastOriginFinal

/-! The moving-origin conclusion uses the same rational launch for
all finite lists. The fixed-origin statement retains its exceptions. -/
namespace Three.Outward
noncomputable section
open RealPhase RealPhase.Data Set FastOrigin

section
variable {m : Data} {q v : Point} {d a s : ℝ} {I : Set ℝ} {p w : ℝ → Triple}
    (h : Test m q v d a) (c : m.CartesianMotion I p w)
    (i : s ∈ I) (x : p s = m.body q) (y : w s = m.body v)

include h c i x y in
theorem Test.windows {n : ℕ} (r : Fin (n+1) → ℝ) :
    Windows I p w (level m q v) r ↔ Function.Injective r := by
  have k : (p s,w s) ∈ level m q v := by rw [x,y]; exact h.onLevel
  exact (FastOrigin.spatial c i k r).trans (and_iff_left (h.determining c i x y).2)

include h c i x y in
theorem Test.exceptions {ι : Type} [Countable ι] {k : ι → ℕ}
    (r : ∀ j, Fin (k j) → ℝ) (nz : ∀ j l, r j l ≠ 0) (inj : ∀ j, Function.Injective (r j)) :
    {u ∈ I | ¬∀ j, FastSeed.Complete m (level m q v) (r j) (p u,w u)}.Countable := by
  have g : (p s,w s) ∈ level m q v := by rw [x,y]; exact h.onLevel
  have outside : ExitSpatial.outside (p s,w s) := by rw [x,y]; exact h.outside
  have spin := ExitSpatial.spin g outside
  exact FastOrigin.simultaneous (FastHead.spatial m _ spin) (m.shell_real _ _).2.1
    (FastCatalog.spatial_room m _ _) c (fun _ j => (m.shell_real _ _).2.1 c i j g)
    (h.determining c i x y).1 nz inj

end

namespace Example

/-- A single unconditional launch, with the orbit chosen before the
number of observations and their real rates. -/
theorem realized :
    ∃ I p w, m.CartesianMotion I p w ∧ Ici 0 ⊆ I ∧ p 0 = P ∧ w 0 = V₀ ∧
      (∀ t : ℝ, 0 ≤ t → ∀ e, (5/2)*(1+t) < RealPhase.dist (p t).pair e) ∧
      equationsOf (Trace.arc I p w) = equationsOf (m.shell (148343/60) ![180,90,0]) ∧
      ∀ n (r : Fin (n+1) → ℝ),
        Windows I p w (m.shell (148343/60) ![180,90,0]) r ↔ Function.Injective r := by
  obtain ⟨I,p,w,_,c,b,j,l,_,_,_,g⟩ := passes.flight
  rw [← shell_eq]
  exact ⟨I,p,w,c,b,j.trans positions,l.trans velocities,g,
    (passes.determining c (b self_mem_Ici) j l).1,
    fun _ r => passes.windows c (b self_mem_Ici) j l r⟩

end Example
end
end Three.Outward
