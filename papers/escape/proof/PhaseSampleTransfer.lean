import PhaseDegreeFinal

/-! Move the line interpolation at the smallest sampled energy to every endpoint. -/
namespace Three.PhaseSample
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ} {L : Finset ℝ} {F : CartesianRing}


theorem endpoint (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (g : Segment m h t j ℓ f₁ f₂ f₃ f₄) (d : Basis j ℓ e X Y)
    (u : ∀ k∈L,h≤k) (n : F.totalDegree<L.card*2)
    (f : ∀ k∈L,F∈cartEquations (SpinRates.states m k ℓ t j e)) (α : ℝ) :
    MvPolynomial.eval (cartVars (PhaseResolve.start m t j ℓ X Y (f₁ 1) (f₂ 1) α (f₄ 1))) F=0 := by
  let z:=fun s a=>cartVars (PhaseResolve.start m t j ℓ X Y (f₁ s) (f₂ s) a (f₄ s))
  have i:=LinearAfter.test (z:=z) (Regular.const α).sq (PhaseExtend.coordinates g d) F
  have q:=PhaseBand.compose i (Regular.const α)
  apply q.vanish
  have a:=g.rule.cont.eventually (lt_mem_nhds g.surplus)
  filter_upwards [g.positive,a] with s p c
  apply PhaseDegree.launch l w d p.1 p.2.1 p.2.2.1 p.2.2.2 _ n f
  exact fun k v=>lt_of_lt_of_le c ((PhaseDegree.affordable l m t j _ _ _ _).monotone (u k v))

theorem propagate (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : ∀ k∈L, Live m k ℓ t j e)
    (f : ∀ k∈L,F∈cartEquations (SpinRates.states m k ℓ t j e))
    (n : F.totalDegree<L.card*2) : F∈cartEquations (whole m ℓ t j) := by
  have ne:L.Nonempty:=Finset.card_pos.mp (by omega)
  have h:=a _ (L.min'_mem ne)
  have d:=PhaseWhole.direction h
  intro r b
  obtain ⟨k,v⟩:=assign l d b
  obtain ⟨X,Y,A,D,R,α,β,i,p,t₁,q,u,_,g⟩:=PhaseResolve.model l d v
  obtain ⟨x,y,o,b,c,gx,gy,_,gb⟩:=PhaseLink.link l (PhaseAnchor.available l w h) p t₁ q u β
  have j:=endpoint l w c i (fun _ u=>L.min'_le _ u) n f α
  rw [gx,gy,gb] at j
  rw [g]
  exact j

end
end Three.PhaseSample
