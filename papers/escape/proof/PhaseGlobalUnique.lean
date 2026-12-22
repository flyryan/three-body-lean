import PhaseGlobalExtract

/-! Taking all midpoint states as the residual set makes the representation unique. -/
namespace Three.PhaseGlobal
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole PhaseSample PhaseCut PhaseWindow PhaseSpread PhaseRim PhaseList
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ} {T : Set Snapshot} {F : Set ℝ}


def canonical (m : Data) (t : Edge) (ℓ : V ℝ) (F : Set ℝ) (T : Set Snapshot) :=
  DataSet m t ℓ F T ∧ ∀ h∈F, PhaseCompass.level m t ℓ h ⊆ T

lemma add_midpoint (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : LineComplete.sliced m S) (u : m.Persists S) (p : h∈seen m ℓ t true e S) :
    PhaseCompass.level m t ℓ h ⊆ PhaseMidpoint.portion t S := by
  intro r b
  obtain ⟨d,i⟩:=(PhaseAnnex.identify w e).mp b
  exact ⟨(PhaseSample.fills l w a u p).2 d,i⟩

lemma portion (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : canonical m t ℓ F T) (e : V ℝ) :
    PhaseMidpoint.portion t (pieces m t ℓ e F T)=T := by
  ext r
  constructor
  · rintro ⟨i,n⟩
    rcases i with i|⟨h,v,b⟩
    · exact i
    exact a.2 h v ((PhaseAnnex.identify w e).mpr ⟨b,n⟩)
  exact fun y=>⟨Or.inl y,a.1.midpoint y⟩

theorem unique {G : Set ℝ} {U : Set Snapshot}
    (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : canonical m t ℓ F T) (b : canonical m t ℓ G U)
    (q : pieces m t ℓ e F T=pieces m t ℓ e G U) : F=G ∧ T=U :=
  ⟨(seen_exact l w a.1 e).symm.trans ((congrArg (seen m ℓ t true e) q).trans
      (seen_exact l w b.1 e)),
    (portion w a e).symm.trans ((congrArg (PhaseMidpoint.portion t) q).trans
      (portion w b e))⟩

end
end Three.PhaseGlobal
