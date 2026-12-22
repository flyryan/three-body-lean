import PhaseCompassFinal

/-! The entire extra Euler level uses the same alignment and stays fixed under the flow. -/
namespace Three.PhaseAnnex
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole PhaseSample PhaseCut PhaseWindow PhaseSpread PhaseRim
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ} {T : Set Snapshot}


lemma inactive (i : r∈PhaseCompass.level m t ℓ k) : ¬Active t r := by
  exact not_or.mpr ⟨not_not.mpr ((PhaseExclusion.zero _ _).mpr i.2.pos),
    not_not.mpr ((PhaseExclusion.zero _ _).mpr i.2.vel)⟩

lemma alignment (w : twin m t=Jacobi.opposite m (Axial.right t))
    (i : r∈m.shell k ℓ) (n : ¬Active t r) :
    Sector t true ℓ r := by
  obtain ⟨y,z⟩:=not_or.mp n
  have x:=not_ne_iff.mp y
  have u:=not_ne_iff.mp z
  have a:ℓ=mu m t true • (Axial.H t r.1.pair ×₃ Axial.H t r.2.pair)+
      mu m t false • (B t r.1.pair ×₃ B t r.2.pair):=
    i.2.2.symm.trans (PhaseKinetic.spin w i.1.2.1 _ true)
  rw [x,zero_cross,smul_zero,zero_add] at a
  change (Axial.H t r.1.pair ×₃ ℓ=0 ∧ ℓ ⋆₃ B t r.1.pair=0) ∧
    (Axial.H t r.2.pair ×₃ ℓ=0 ∧ ℓ ⋆₃ B t r.2.pair=0)
  simp only [x,u,zero_cross,a,mul_dot,cross_dot_r,cross_dot_l,mul_zero,and_self]

theorem identify (w : twin m t=Jacobi.opposite m (Axial.right t)) (e : V ℝ) :
    r∈PhaseCompass.level m t ℓ k ↔
      r∈SpinRates.states m k ℓ t true e ∧ ¬Active t r := by
  constructor
  · intro b
    have y:=inactive b
    exact ⟨⟨b.1,alignment w b.1 y,by simp⟩,y⟩
  rintro ⟨i,y⟩
  exact ⟨i.1,PhaseCritical.similar w y⟩

theorem stays (m : Data) (t : Edge) (ℓ : V ℝ) (k : ℝ) :
    m.Persists (PhaseCompass.level m t ℓ k) := by
  intro I p v c s u i o b
  exact ((ApsisEnergy.same b).mp (contains_arc c i (holds o))).1

end
end Three.PhaseAnnex
