import PhasePersistenceWindow

/-! The disconnected sample spectrum disappears when a match is required to last. -/
namespace Three.PhasePersistence
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole PhaseSample PhaseCut PhaseWindow PhaseSpread PhaseMinimum PhaseCoincide
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ} {d J : ℝ}


theorem forces_whole (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : LineComplete.polynomial m S) (u : m.Persists S) (v : ∀ r∈S, m.Valid r)
    (p : h∈seen m ℓ t true e S) (g : PhaseCoincide.surplus m t ℓ h) :
    whole m ℓ t true ⊆ S :=
  PhaseSpread.rotating l w a u v p (open_match l g)

open PhaseExample in
lemma unit_options (h : ℝ) :
    PhaseCoincide.surplus PhaseExample.data .x normal h ↔ h= -5/4 ∨ h=55/4 ∨ h=75/4 := by
  obtain ⟨p,q,f⟩:=coefficients
  simp only [PhaseCoincide.surplus,PhaseFinite.options,Set.mem_insert_iff,Set.mem_singleton_iff,
    PhaseMinimum.size,PhaseMinimum.threshold,PhaseMinimum.optimal,
    floorEnergy,PhasePotential.sum,p,q,f]
  apply or_congr _ (or_congr _ _)
  all_goals constructor <;> intro w <;> linarith only [w]

open PhaseExample in
theorem comparison {I' : Set ℝ} {s' : ℝ} {p' v' : ℝ→Triple}
    (a : PhaseExample.data.CartesianMotion I p v) (i : s∈I)
    (x : p s=points) (y : v s=PhaseExample.rates)
    (b : PhaseExample.data.CartesianMotion I' p' v') (o : s'∈I') :
    cartEquations (arc I p v) ≤ cartEquations (arc I' p' v') ↔
      (p' s',v' s')∈SpinRates.states PhaseExample.data (-2) normal .x true 0 := by
  have z:(p s,v s)=(points,PhaseExample.rates):=by rw [x,y]
  rw [PhaseCoincide.motion (e:=0) (h:= -2) nonzero pair a i
    (z.symm ▸ PhaseExample.sector) (z.symm ▸ PhaseExample.active) b o]
  exact or_iff_left (fun j=> (by norm_num [unit_options] : ¬PhaseCoincide.surplus PhaseExample.data .x normal (-2)) j.2.2)

open PhaseExample in
theorem required {I' : Set ℝ} {s' : ℝ} {p' v' : ℝ→Triple}
    (a : PhaseExample.data.CartesianMotion I p v) (i : s∈I)
    (x : p s=points) (y : v s=PhaseExample.rates)
    (b : PhaseExample.data.CartesianMotion I' p' v') (o : s'∈I')
    (g : cartEquations (arc I p v) ≤ cartEquations (arc I' p' v')) :
    PhaseExample.data.energy (p' s') (v' s')= -2 :=
  ((comparison a i x y b o).mp g).1.2.1

end
end Three.PhasePersistence
