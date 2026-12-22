import PhaseWholeCover

/-! At fixed angular momentum, the entire aligned family is preserved and polynomial. -/
namespace Three.PhaseWhole
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ}


theorem subset (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t)) :
    SpinRates.states m h ℓ t j e ⊆ whole m ℓ t j := by
  intro r i
  exact ⟨i.1.1,i.2.1,(spin_iff l w i.1.1.2.1 i.2.1).mp i.1.2.2⟩

theorem persists (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t)) (j : Bool) :
    m.Persists (whole m ℓ t j) := by
  intro I p v a x y i k d
  have f:=PhasePrice.member l w d.1 d.2 rfl
  exact subset l w (stays l w _ _ _ a i k f)

theorem retained (a : ordinaryZeros (whole m ℓ t j) r) : Oriented m t j ℓ r := by
  have u:=Vec.const ℓ
  exact ⟨⟨⟨((location t j).cross u).transfer a (fun _ i=>i.2.1.1.1),
    (u.dot (location t (!j))).transfer a (fun _ i=>i.2.1.1.2)⟩,
    ⟨((velocity t j).cross u).transfer a (fun _ i=>i.2.1.2.1),
    (u.dot (velocity t (!j))).transfer a (fun _ i=>i.2.1.2.2)⟩⟩,
    ((location t (!j)).cross (velocity t (!j))).transfer a (fun _ i=>i.2.2)⟩

theorem polynomial (m : Data) (ℓ : V ℝ) (t : Edge) (j : Bool) :
    LineComplete.polynomial m (whole m ℓ t j) :=
  (equations (m:=m) (S:=whole m ℓ t j) (fun _ i=>i.1)).mpr fun _ v a=>⟨v,retained a⟩

end
end Three.PhaseWhole
