import PhaseSelectCover

/-! A preserved subset of the matched equations cannot contain further points below the open threshold. -/
namespace Three.PhaseSelect
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole PhaseSample PhaseCut PhaseWindow PhaseSpread PhaseCoincide
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ} {T : Set Snapshot}


lemma contained (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : Live m h ℓ t true e) (u : m.Persists S) (v : ∀ r∈S,m.Valid r)
    (g : ¬openSign (core m t) (flank m t) (toll m t true ℓ) h)
    (z : cartEquations (SpinRates.states m h ℓ t true e) ≤ cartEquations S) :
    S ⊆ SpinRates.states m h ℓ t true e := by
  rintro ⟨P,V⟩ i
  obtain ⟨I,p,w',d,x,y,c⟩:=m.local_existence (v _ i)
  have j:(p 0,w' 0)∈S:=by rwa [x,y]
  rw [←x,←y]
  apply (PhasePersistence.regular l w a c d g).mp
  rintro _ b _ ⟨r,o,rfl⟩
  exact z b _ (u c d o j)

theorem level (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : LineComplete.polynomial m S) (u : m.Persists S)
    (v : S ⊆ whole m ℓ t true) (p : (cartEquations S).IsPrime)
    (i : r∈S) (g : Active t r) (e : V ℝ) (n : S≠whole m ℓ t true) :
    ∃ h, Live m h ℓ t true e ∧ sealed (core m t) (flank m t) (toll m t true ℓ) h ∧
      S=SpinRates.states m h ℓ t true e := by
  have y:∀ r∈S,m.Valid r:=fun _ g=>(v g).1
  have f:(seen m ℓ t true e S).Finite:=by
    by_contra k
    exact n (v.antisymm (PhaseSample.forces l w a u y k))
  obtain ⟨h,d,o⟩:=select l w v p i g f
  obtain ⟨b,q⟩:=PhaseSample.fills l w a.sliced u d
  have z:=fun s=>n (v.antisymm (PhaseSpread.rotating l w a u y d s))
  have H:=(contained l w b u y z o).antisymm q
  exact ⟨h,b,(PhaseSeal.exact_level l w b).mp (H ▸ a),H⟩

end
end Three.PhaseSelect
