import PhaseListUnion

/-! Data for a finite family of full physical levels and a polynomial selection of midpoint fibers. -/
namespace Three.PhaseList
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole PhaseSample PhaseCut PhaseWindow PhaseSpread PhaseRim
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ} {T : Set Snapshot} {F : Set ℝ}


def pieces (m : Data) (t : Edge) (ℓ e : V ℝ) (F : Set ℝ) (T : Set Snapshot) :=
  union (fun h=>SpinRates.states m h ℓ t true e) F T

def permitted (m : Data) (t : Edge) (ℓ : V ℝ) (h : ℝ) :=
  PhaseMinimum.threshold m t ℓ<h ∧
  (PhaseCut.sealed (core m t) (flank m t) (toll m t true ℓ) h ∨ boundaryCase m t ℓ h)

structure DataSet (m : Data) (t : Edge) (ℓ : V ℝ) (F : Set ℝ) (T : Set Snapshot) : Prop where
  finite : F.Finite
  ranges : ∀ h∈F,permitted m t ℓ h
  aligned : T ⊆ whole m ℓ t true
  midpoint : T ⊆ PhaseSelect.midpoint t
  polynomial : LineComplete.polynomial m T
  fibers : PhaseMidpoint.closed m t ℓ T
  boundary : ∀ h∈F,boundaryCase m t ℓ h → PhaseCompass.level m t ℓ (PhaseRim.energy m t ℓ h) ⊆ T

lemma pieces_valid (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (d : DataSet m t ℓ F T) : pieces m t ℓ e F T ⊆ whole m ℓ t true := by
  rintro r (i|⟨_,_,i⟩)
  · exact d.aligned i
  exact PhaseWhole.subset l w i

theorem pieces_persist (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (d : DataSet m t ℓ F T) (e : V ℝ) :
    m.Persists (pieces m t ℓ e F T) := by
  intro I p z c s x i o y
  rcases y with y|⟨h,u,y⟩
  · exact .inl (PhaseMidpoint.persisting l w d.aligned d.midpoint d.fibers c i o y)
  exact .inr ⟨h,u,PhaseRegion.stays l w _ _ _ c i o y⟩

theorem seen_exact (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (d : DataSet m t ℓ F T) (e : V ℝ) :
    seen m ℓ t true e (pieces m t ℓ e F T) = F := by
  ext h
  constructor
  · rintro ⟨r,y,i,n⟩
    rcases y with b|⟨k,u,b⟩
    · exact False.elim (d.midpoint b n)
    have z:k=h:=b.1.2.1.symm.trans i.1.2.1
    exact z ▸ u
  intro y
  obtain ⟨r,i,n⟩:=(PhaseOrbitBase.live (e:=e) l w).mpr (d.ranges h y).1
  exact ⟨r,.inr ⟨h,y,i⟩,i,n⟩

end
end Three.PhaseList
