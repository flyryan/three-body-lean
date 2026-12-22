import PhaseRealFinal

/-! A real signed solution lies on the same angular level and may have a lower physical energy. -/
namespace Three.PhasePrice
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseRegion PhaseMinimum 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {u v₀ J C D₀ : ℝ}

def actual (m : Data) (t : Edge) (h A R : ℝ) :=
  h+core m t/A+flank m t/R-core m t/|A|-flank m t/|R|

lemma member (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : m.Valid r) (g : Oriented m t j ℓ r) (z : m.energy r.1 r.2=k) :
    r∈SpinRates.states m k ℓ t j (Place.bearing t r.1.pair) :=
  ⟨⟨a,z,(PhaseKinetic.spin_iff l w a.2.1 g.1).mpr g.2⟩,g.1,fun _=>rfl⟩

lemma sizes (b : Lengths m h t j e r A R) :
    RealPhase.dist r.1.pair t=|A| ∧ span t r.1.pair=|R| := by
  constructor
  · exact (sq_eq_sq₀ (d_nn _ _) (abs_nonneg A)).mp
      ((base_sq t _).trans (b.2.2.1.trans (sq_abs A).symm))
  exact (sq_eq_sq₀ (s_nn _ _) (abs_nonneg R)).mp
    ((span_sq t _).trans (b.2.2.2.1.trans (sq_abs R).symm))

theorem energy (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : m.Valid r) (g : Oriented m t j ℓ r) (b : Lengths m h t j e r A R) :
    m.energy r.1 r.2=actual m t h A R := by
  have z:=b.2.2.2.2.2
  rw [speed_eq w j a.2.2] at z
  rw [Data.energy,PhasePotential.value w a.2.1 (perp l g.1.1),
    (sizes b).1,(sizes b).2,actual]
  linarith only [z]

end
end Three.PhasePrice
