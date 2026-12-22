import PhaseSelectEqual

/-! Complete classification of prime families containing changing motions on a fixed spinning alignment. -/
namespace Three.PhaseSelect
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole PhaseSample PhaseCut PhaseWindow PhaseSpread PhaseCoincide
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ} {T : Set Snapshot}


def family (m : Data) (ℓ : V ℝ) (t : Edge) (j : Bool) (S : Set Snapshot) :=
  S ⊆ whole m ℓ t j ∧ LineComplete.polynomial m S ∧ m.Persists S ∧
    (cartEquations S).IsPrime ∧ ∃ r∈S,Active t r

def single (m : Data) (ℓ : V ℝ) (t : Edge) (h : ℝ) :=
  PhaseMinimum.threshold m t ℓ<h ∧ sealed (core m t) (flank m t) (toll m t true ℓ) h

lemma full_family (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (j : Bool) : family m ℓ t j (whole m ℓ t j) := by
  obtain ⟨e,p⟩:=PhasePrime.plenty l w j
  obtain ⟨r,a,n⟩:=p 1 one_pos
  exact ⟨Set.Subset.rfl,PhaseWhole.polynomial _ _ _ _,PhaseWhole.persists l w j,
    PhasePrime.irreducible l w j,r,PhaseWhole.subset l w a,n⟩

theorem classify (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (e : V ℝ) :
    family m ℓ t j S ↔ S=whole m ℓ t j ∨ j=true ∧
      ∃ h,single m ℓ t h ∧ S=SpinRates.states m h ℓ t true e := by
  constructor
  · rintro ⟨v,a,u,p,r,i,g⟩
    rcases j with _|_
    · exact .inl (PhasePrime.minimal l w a u v ⟨r,i⟩)
    by_cases n:S=whole m ℓ t true
    · exact .inl n
    obtain ⟨h,b,q,z⟩:=level l w a u v p i g e n
    exact .inr ⟨rfl,h,⟨(PhaseOrbitBase.live l w).mp b,q⟩,z⟩
  rintro (rfl|⟨rfl,h,⟨q,i⟩,rfl⟩)
  · exact full_family l w j
  have b:Live m h ℓ t true e:=(PhaseOrbitBase.live l w).mpr q
  exact ⟨PhaseWhole.subset l w,(PhaseSeal.exact_level l w b).mpr i,
    PhaseRegion.stays l w _ _ _,(PhaseRegion.geometry l w b).2.2.2.1,b⟩

end
end Three.PhaseSelect
