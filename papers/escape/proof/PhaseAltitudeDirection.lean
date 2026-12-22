import PhaseOrbitBaseFinal

/-! A rotating altitude requires an oriented base parallel to angular momentum. -/
namespace Three.PhaseAltitude
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseMinimum PhaseOrbitBase
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}

def Direction (ℓ e : V ℝ) := e ⋆₃ e=1 ∧ e ×₃ ℓ=0

theorem direction (i : r∈SpinRates.states m h ℓ t false e) : Direction ℓ e := by
  rw [←i.2.2 rfl]
  refine ⟨SpinTurn.bearing_unit i.1.1 t,?_⟩
  have k : B t r.1.pair ×₃ ℓ=0 := i.2.1.1.1
  rw [Place.bearing,Place.normed,scaled_cross,k,smul_zero]

theorem active (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (i : r∈SpinRates.states m h ℓ t false e) : PhaseRegion.Active t r := by
  by_contra n
  have f:=(PhaseRegion.inactive l w i n).1
  contradiction

lemma layout (m : Data) (t : Edge) (l : ℓ≠0) (d : Direction ℓ e) (a : 0<c) :
    ∃ P, Layout m t false ℓ e P ∧ RealPhase.dist P.pair t=c ∧
      radius t false P ⋆₃ radius t false P=1 := by
  obtain ⟨y,u,g⟩:=unit_perp ℓ
  obtain ⟨b,k⟩:=made m t (c • e) y
  have f:=distance d.1 a b
  refine ⟨make m t (c • e) y,⟨regular m t (smul_ne_zero a.ne' (SpinTurn.unit_ne d.1))
    (by rw [mul_dot,PhaseExclusion.perpendicular l d.2 g,mul_zero]),
    m.body_centered _,⟨?_,?_⟩,?_⟩,f,?_⟩
  · change B t _ ×₃ ℓ=0
    rw [b,scaled_cross,d.2,smul_zero]
  · change ℓ ⋆₃ Axial.H t _=0
    rw [k,g]
  · intro _
    rw [Place.bearing,Place.normed,f,b,inv_smul_smul₀ a.ne']
  change Axial.H t _ ⋆₃ Axial.H t _=1
  rw [k,u]

end
end Three.PhaseAltitude
