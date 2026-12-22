import PhaseExampleMotion

/-! An actual ordinary Newtonian orbit exists and every such ordinary arc gives the disconnected energy set. -/
namespace Three.PhaseExample
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseRegion PhaseMinimum PhasePrice PhaseSpectrum PhaseBaseEnergy
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {u v₀ J C D₀ : ℝ} {d δ K : ℝ}

theorem spectrum (a : data.CartesianMotion I p v) (i : s∈I)
    (x : p s=points) (y : v s=rates) :
    ∀ k:ℝ, Energy data (arc I p v) k ↔ k= -2 ∨ -6≤k ∧ k≤ -4 := by
  intro k
  obtain ⟨b,g,u⟩:=coefficients
  have z:(p s,v s)=(points,rates):=by rw [x,y]
  exact (PhaseBaseEnergy.ordinary (e:=0) (h:= -2) nonzero pair a i
    (z.symm ▸ sector) (z.symm ▸ active)).trans (interval b g u)

theorem exists_arc :
    ∃ (I : Set ℝ) (p v : ℝ→Triple), data.CartesianMotion I p v ∧ 0∈I ∧
      p 0=points ∧ v 0=rates ∧
      ∀ k:ℝ, Energy data (arc I p v) k ↔ k= -2 ∨ -6≤k ∧ k≤ -4 := by
  obtain ⟨I,p,v,c,i,x,y,_⟩:=(PhaseBarrier.launches nonzero pair).mpr sector
  exact ⟨I,p,v,c,i,x,y,spectrum c i x y⟩

end
end Three.PhaseExample
