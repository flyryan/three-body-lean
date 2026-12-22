import PhaseCompareHeight

/-! Recover the physical bearing at equal energy, then distinguish any two changing levels. -/
namespace Three.PhaseCompare
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole PhaseSample PhaseCut PhaseWindow PhaseSpread 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ}


lemma recover (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : Live m h ℓ t j e) (v : m.Valid r)
    (x : ordinaryZeros (SpinRates.states m h ℓ t j e) r) (z : m.energy r.1 r.2=h) :
    r∈SpinRates.states m h ℓ t j e := by
  obtain ⟨f,A,R,d⟩:=(PhaseRoots.lifts l (PhaseWhole.direction a)).mp
    (PhaseLift.necessary l w x)
  have p:=PhasePrice.member l w v f z
  refine ⟨p.1,p.2.1,?_⟩
  rintro rfl
  exact PhaseHalf.bearing l ((PhaseAltitude.live l w).mp a) f.1.1 d
    (((PhasePrice.upper l w v f d).2.mp z).1)

lemma expensive (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : Live m h ℓ t j e) (b : Live m k ℓ t j z)
    (u : cartEquations (SpinRates.states m h ℓ t j e) ≤
      cartEquations (SpinRates.states m k ℓ t j z)) : k≤h := by
  obtain ⟨r,i,_⟩:=b
  exact PhaseSpectrum.upper l w a ⟨r,i.1.1,fun _ f=>u f r i,i.1.2.1⟩

theorem levels (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : Live m h ℓ t j e) (b : Live m k ℓ t j z) :
    cartEquations (SpinRates.states m h ℓ t j e) ≤
      cartEquations (SpinRates.states m k ℓ t j z) ↔ h=k ∧ (j=false → z=e) := by
  constructor
  · intro u
    have h' := le_antisymm (expensive l w b a (equal_ideals l w a b u).ge)
      (expensive l w a b u)
    refine ⟨h',fun v=>?_⟩
    obtain ⟨r,i,_⟩:=b
    have p:=recover l w a i.1.1 (fun _ f=>u f r i) (i.1.2.1.trans h'.symm)
    exact (i.2.2 v).symm.trans (p.2.2 v)
  rintro ⟨rfl,p⟩
  intro F i r g
  exact i r ⟨g.1,g.2.1,fun w=>(g.2.2 w).trans (p w)⟩

end
end Three.PhaseCompare
