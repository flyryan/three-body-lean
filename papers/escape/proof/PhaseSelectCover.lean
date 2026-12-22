import PhasePersistenceFinal

/-! A proper family has finitely many active levels and a possible set of midpoints. -/
namespace Three.PhaseSelect
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole PhaseSample PhaseCut PhaseWindow PhaseSpread PhaseCoincide
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ} {T : Set Snapshot}


def midpoint (t : Edge) : Set Snapshot := {r | ¬Active t r}

lemma inactive_zero (a : ordinaryZeros (midpoint t) r) : ¬Active t r := by
  have x : Axial.H t r.1.pair=0:=(PhaseLift.location t true).transfer a
    (fun _ f=>not_ne_iff.mp (not_or.mp f).1)
  have y : Axial.H t r.2.pair=0:=(PhaseLift.velocity t true).transfer a
    (fun _ f=>not_ne_iff.mp (not_or.mp f).2)
  exact not_or.mpr ⟨not_not.mpr x,not_not.mpr y⟩

def piece (m : Data) (ℓ : V ℝ) (t : Edge) (e : V ℝ) : Option ℝ → Set Snapshot
  | none => midpoint t
  | some k => SpinRates.states m k ℓ t true e

lemma partition (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (v : S ⊆ whole m ℓ t true) (e : V ℝ) :
    ∀ r∈S,∃ i∈insert (none:Option ℝ) (some '' seen m ℓ t true e S),
      r∈piece m ℓ t e i := by
  intro r g
  by_cases n : Active t r
  · have y:=v g
    have a:=PhaseSpread.rebearing (PhasePrice.member l w y.1 y.2 rfl) e
    exact ⟨some (m.energy r.1 r.2),Set.mem_insert_of_mem _ ⟨_,⟨r,g,a,n⟩,rfl⟩,a⟩
  exact ⟨none,Set.mem_insert _ _,n⟩

theorem select (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (v : S ⊆ whole m ℓ t true) (p : (cartEquations S).IsPrime)
    (i : r∈S) (g : Active t r) (f : (seen m ℓ t true e S).Finite) :
    ∃ h∈seen m ℓ t true e S,cartEquations (SpinRates.states m h ℓ t true e) ≤ cartEquations S := by
  obtain ⟨j,b,y⟩:=PhaseFinite.choose ((f.image some).insert none) p (piece m ℓ t e)
    (partition l w v e)
  rcases Set.mem_insert_iff.mp b with d|⟨h,o,d⟩
  · subst j
    exact False.elim (inactive_zero (r:=r) (t:=t) (fun _ z=>y z r i) g)
  subst j
  exact ⟨h,o,y⟩

end
end Three.PhaseSelect
