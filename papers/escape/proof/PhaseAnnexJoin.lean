import PhaseAnnexClosed

/-! Finite unions, intersections and hull closure for ordinary polynomial sets. -/
namespace Three.PhaseAnnex
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole PhaseSample PhaseCut PhaseWindow PhaseSpread PhaseRim
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ} {T : Set Snapshot}


lemma either (x : ordinaryZeros (S ∪ T) r) : ordinaryZeros S r ∨ ordinaryZeros T r := by
  by_contra! b
  obtain ⟨a,c⟩:=b
  unfold ordinaryZeros at a c
  push Not at a c
  obtain ⟨P,y,u⟩:=a
  obtain ⟨Q,z,v⟩:=c
  have i:P*Q∈cartEquations (S ∪ T):=by
    rintro k (h|h) <;> rw [map_mul]
    · exact mul_eq_zero.mpr (.inl (y k h))
    exact mul_eq_zero.mpr (.inr (z k h))
  exact mul_ne_zero u v (by rw [←map_mul];exact x _ i)

lemma join (a : LineComplete.polynomial m S) (b : LineComplete.polynomial m T)
    (v : ∀ r∈S,m.Valid r) (w : ∀ r∈T,m.Valid r) :
    LineComplete.polynomial m (S ∪ T) := by
  have d:∀ r∈S ∪ T,m.Valid r:=fun r i=>i.elim (v r) (w r)
  apply (PhaseWhole.equations d).mpr
  exact fun r i g=>(either g).imp ((PhaseWhole.equations v).mp a r i)
    ((PhaseWhole.equations w).mp b r i)

lemma both (a : LineComplete.polynomial m S) (b : LineComplete.polynomial m T)
    (v : ∀ r∈S,m.Valid r) (w : ∀ r∈T,m.Valid r) :
    LineComplete.polynomial m (S ∩ T) := by
  have d:∀ r∈S ∩ T,m.Valid r:=fun r i=>v r i.1
  apply (PhaseWhole.equations d).mpr
  intro r i g
  exact ⟨(PhaseWhole.equations v).mp a r i fun _ f=>g _ (fun _ y=>f _ y.1),
    (PhaseWhole.equations w).mp b r i fun _ f=>g _ (fun _ y=>f _ y.2)⟩

lemma join_preserved (a : m.Persists S) (b : m.Persists T) : m.Persists (S ∪ T) :=
  fun _ _ _ c _ _ i j y=>y.imp (a c i j) (b c i j)

end
end Three.PhaseAnnex
