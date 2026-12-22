import PhaseMidpointFinal

/-! A point of the zero set of a finite union belongs to a zero set of an individual piece. -/
namespace Three.PhaseList
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole PhaseSample PhaseCut PhaseWindow PhaseSpread PhaseRim
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ} {T : Set Snapshot} {F : Set ℝ}


def union (W : ℝ→Set Snapshot) (F : Set ℝ) (T : Set Snapshot) :=
  {r | r∈T ∨ ∃ h∈F,r∈W h}

lemma empty (W : ℝ→Set Snapshot) (T : Set Snapshot) : union W ∅ T=T := by
  ext
  simp [union]

lemma insert_eq (W : ℝ→Set Snapshot) (h : ℝ) (F : Set ℝ) (T : Set Snapshot) :
    union W (insert h F) T=W h ∪ union W F T := by
  ext r
  simp only [union,Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_union]
  constructor
  · rintro (v|⟨k,y|y,b⟩)
    · exact .inr (.inl v)
    · exact .inl (y ▸ b)
    exact .inr (.inr ⟨k,y,b⟩)
  rintro (i|v|⟨k,y,b⟩)
  · exact .inr ⟨h,.inl rfl,i⟩
  · exact .inl v
  exact .inr ⟨k,.inr y,b⟩

theorem component {W : ℝ→Set Snapshot} (f : F.Finite)
    (y : ordinaryZeros (union W F T) r) :
    ordinaryZeros T r ∨ ∃ h∈F,ordinaryZeros (W h) r := by
  induction F,f using Set.Finite.induction_on with
  | empty =>
    rw [empty] at y
    exact .inl y
  | @insert h F _ _ ih =>
    rw [insert_eq] at y
    rcases PhaseAnnex.either y with d|d
    · exact .inr ⟨h,Set.mem_insert _ _,d⟩
    rcases ih d with z|⟨k,i,z⟩
    · exact .inl z
    exact .inr ⟨k,Set.mem_insert_of_mem _ i,z⟩

end
end Three.PhaseList
