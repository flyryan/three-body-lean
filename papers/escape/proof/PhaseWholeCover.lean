import PhaseWholeEnergy

/-! A full interval of energies in one orientation forces the entire aligned zero locus. -/
namespace Three.PhaseWhole
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ}


lemma direction (a : Live m h ℓ t j e) : j=false → PhaseAltitude.Direction ℓ e := by
  rintro rfl
  obtain ⟨_,i,_⟩:=a
  exact PhaseAltitude.direction i

theorem cover (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : Live m h ℓ t j e) (u : PhaseBand.Band m h ℓ t j e S)
    (b : r∈whole m ℓ t j) : ordinaryZeros S r := by
  have d:=direction a
  obtain ⟨k,f⟩:=assign l d b
  obtain ⟨X,Y,A,D,R,α,β,i,p,t₁,n,v,_,g⟩:=PhaseResolve.model l d f
  obtain ⟨x,y,o,b,c,gx,gy,_,gb⟩:=PhaseLink.link l (PhaseAnchor.available l w a) p t₁ n v β
  have h:=PhaseBand.endpoint l w c i u α
  rw [gx,gy,gb] at h
  intro F hF
  rw [g]
  exact h F hF

theorem equations (v : ∀ r∈S,m.Valid r) : LineComplete.polynomial m S ↔
    ∀ r, m.Valid r → ordinaryZeros S r → r∈S := by
  constructor
  · rintro ⟨n,f,g⟩ r d z
    exact (g r d).mpr fun i=>z (f i) (cart_iff.mpr fun q a=>(g q (v q a)).mp a i)
  intro h
  obtain ⟨n,f,w⟩:=finite_ordinary S
  refine ⟨n,f,fun r a=>?_⟩
  rw [←w]
  exact ⟨fun b p i=>cart_iff.mp i r b,h _ a⟩

theorem entire (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : Live m h ℓ t j e) (u : PhaseBand.Band m h ℓ t j e S)
    (v : ∀ r∈S,m.Valid r) (p : LineComplete.polynomial m S) : whole m ℓ t j ⊆ S :=
  fun _ b=>(equations v).mp p _ b.1 (cover l w a u b)

end
end Three.PhaseWhole
