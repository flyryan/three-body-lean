import PhaseBearingIdeals

/-! Two disjoint position projections with identical position equations but incomparable phase ideals. -/
namespace Three.PhaseBearing
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseMinimum PhaseAltitude
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}

lemma projected {h' : ℝ} (d : Direction ℓ e) :
    Disjoint (Prod.fst '' SpinRates.states m h ℓ t false e)
      (Prod.fst '' SpinRates.states m h' ℓ t false (-e)) := by
  rw [Set.disjoint_left]
  rintro P ⟨r,i,a⟩ ⟨b,k,c⟩
  apply different d
  calc
    e=Place.bearing t r.1.pair:=(i.2.2 rfl).symm
    _=Place.bearing t b.1.pair:=by rw [a.trans c.symm]
    _= -e:=k.2.2 rfl

lemma separate (h : ℝ) (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (d : Direction ℓ e) :
    ¬cartEquations (SpinRates.states m h ℓ t false e)≤
      cartEquations (SpinRates.states m h ℓ t false (-e)) := by
  intro y
  have g:=(PhaseRegion.geometry l w ((live (h:=h) l w).mpr d)).2.2.1
  obtain ⟨r,i⟩:=(nonempty (h:=h) l w).mpr (opposite d)
  have k:=(forces (T:=SpinRates.states m h ℓ t false (-e)) g (fun _ a=>a.1.1) (fun _ a=>⟨a.1.1,a.1.2.1⟩) y) i
  exact different d ((k.2.2 rfl).symm.trans (i.2.2 rfl))

theorem distinct (h : ℝ) (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t)) :
    let S:=SpinRates.states m h ℓ t false (pole ℓ)
    let T:=SpinRates.states m h ℓ t false (-pole ℓ)
    S.Nonempty ∧ T.Nonempty ∧ Disjoint (Prod.fst '' S) (Prod.fst '' T) ∧
    positionEquations S=positionEquations T ∧ ¬cartEquations S≤cartEquations T ∧
    ¬cartEquations T≤cartEquations S := by
  have d:=north l
  have o:=opposite d
  exact ⟨(nonempty l w).mpr d,(nonempty l w).mpr o,projected d,
    same l w ((live l w).mpr d) ((live l w).mpr o),separate h l w d,
    by simpa only [neg_neg] using separate h l w o⟩

theorem exactly_two (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t)) :
    (SpinRates.states m h ℓ t false e).Nonempty ↔ e=pole ℓ ∨ e= -pole ℓ :=
  (nonempty l w).trans (directions l)

end
end Three.PhaseBearing
