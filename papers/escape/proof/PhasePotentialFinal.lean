import PhasePotentialValue

/-! The exact maximum at fixed base, and a strict positive lower bound from the base alone. -/
namespace Three.PhasePotential
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}


lemma bound (w : twin m t=Jacobi.opposite m (Axial.right t)) (z : m.Centered P)
    (b : B t P.pair≠0) (k : B t P.pair ⋆₃ Axial.H t P.pair=0) :
    core m t/RealPhase.dist P.pair t<m.potential P ∧
    m.potential P≤sum m t/RealPhase.dist P.pair t := by
  have f:=lower t P.pair
  have a:=base_pos b
  rw [value w z k,sum,add_div]
  exact ⟨lt_add_of_pos_right _ (div_pos (flank_pos _ _) (a.trans_le f)),
    add_le_add le_rfl (div_le_div_of_nonneg_left (flank_pos _ _).le a f)⟩

theorem maximum (w : twin m t=Jacobi.opposite m (Axial.right t)) (z : m.Centered P)
    (b : B t P.pair≠0) (k : B t P.pair ⋆₃ Axial.H t P.pair=0) :
    m.potential P=sum m t/RealPhase.dist P.pair t ↔ Axial.H t P.pair=0 := by
  rw [value w z k,sum,add_div,add_right_inj,←fixed_iff]
  constructor
  · intro u
    by_contra d
    have p:=(lower _ _).lt_of_ne d
    exact (div_lt_div_of_pos_left (flank_pos m t) (base_pos b) p).ne u
  intro u
  rw [u]

end
end Three.PhasePotential
