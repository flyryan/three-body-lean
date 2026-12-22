import PhaseSelectFinal

/-! The boundary forces one extra physical energy and a turning radius. -/
namespace Three.PhaseRim
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole PhaseSample PhaseCut PhaseWindow PhaseSpread PhaseMinimum
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ} {d J : ℝ}


def turning (c d J : ℝ) := PhaseMinimum.optimal (d-c) J
def extra (c d J h : ℝ) := h-2*c/turning c d J

lemma turn_pos (i : 0<J) (g : edge c d J h) : 0<turning c d J :=
  PhaseMinimum.opt_pos (sub_pos.mpr g.2.1) i

lemma reciprocal (c d J : ℝ) : (opt (d-c) J)⁻¹=turning c d J := by
  rw [opt,turning,PhaseMinimum.optimal,inv_div]

lemma identity (a : 0<c) (i : 0<J) (g : edge c d J h) :
    let R:=turning c d J
    let k:=extra c d J h
    k=floorEnergy (c+d) J+c^2/J ∧ k<h ∧ h<0 ∧
      (k+(c+d)/R)*R^2=J ∧ R*(h-k)=2*c := by
  dsimp only
  have p:=turn_pos i g
  have o:=sub_pos.mpr g.2.1
  refine ⟨?_,sub_lt_self _ (by exact div_pos (mul_pos two_pos a) p),?_,?_,?_⟩
  · rw [extra,g.2.2,turning,PhaseMinimum.optimal,floorEnergy,floorEnergy]
    field_simp
    ring
  · rw [g.2.2,floorEnergy]
    exact neg_neg_of_pos (div_pos (sq_pos_of_pos o) (by positivity))
  · rw [extra,g.2.2,turning,PhaseMinimum.optimal,floorEnergy]
    field_simp
    ring
  rw [extra,sub_sub_cancel,mul_div_cancel₀ _ p.ne']

def boundaryCase (m : Data) (t : Edge) (ℓ : V ℝ) (h : ℝ) :=
  edge (core m t) (flank m t) (toll m t true ℓ) h

def separation (m : Data) (t : Edge) (ℓ : V ℝ) :=
  turning (core m t) (flank m t) (toll m t true ℓ)

def energy (m : Data) (t : Edge) (ℓ : V ℝ) (h : ℝ) :=
  extra (core m t) (flank m t) (toll m t true ℓ) h

theorem costs (l : ℓ≠0) (b : boundaryCase m t ℓ h) :
    let R:=separation m t ℓ
    let k:=energy m t ℓ h
    k=PhaseMinimum.threshold m t ℓ+(core m t)^2/toll m t true ℓ ∧ k<h ∧ h<0 ∧
      (k+PhasePotential.sum m t/R)*R^2=toll m t true ℓ ∧ R*(h-k)=2*core m t :=
  identity (core_pos _ _) (toll_pos _ _ _ l) b

end
end Three.PhaseRim
