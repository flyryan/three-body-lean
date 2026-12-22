import PhaseLiftRead

/-! Every unrestricted real zero retains all the alignment and angular equations. -/
namespace Three.PhaseLift
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {F G : Snapshot → ℝ} {D W : Snapshot → V ℝ}

lemma location (t : Edge) (j : Bool) : Vec (fun r=>axis t j r.1.pair) := by
  refine ⟨axis t j (fun i=>X (.inr i)),fun r=>?_⟩
  rw [Axial.hom]
  have f : eval (cartVars r) ∘ (fun i:Idx=>X (.inr i))=r.1.pair:=by
    funext i
    simp [cartVars]
  rw [f]

lemma velocity (t : Edge) (j : Bool) : Vec (fun r=>axis t j r.2.pair) := by
  refine ⟨axis t j (fun i=>X (.inl i)),fun r=>?_⟩
  rw [Axial.hom]
  have f : eval (cartVars r) ∘ (fun i:Idx=>X (.inl i))=r.2.pair:=by
    funext i
    simp [cartVars]
  rw [f]

def Oriented (m : Data) (t : Edge) (j : Bool) (ℓ : V ℝ) (r : Snapshot) :=
  Sector t j ℓ r ∧ axis t (!j) r.1.pair ×₃ axis t (!j) r.2.pair=turn m t j ℓ

theorem retains (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : ordinaryZeros (SpinRates.states m h ℓ t j e) r) :
    Oriented m t j ℓ r := by
  have u:=Vec.const ℓ
  exact ⟨⟨⟨((location t j).cross u).transfer a (fun _ i=>i.2.1.1.1),
    (u.dot (location t (!j))).transfer a (fun _ i=>i.2.1.1.2)⟩,
    ⟨((velocity t j).cross u).transfer a (fun _ i=>i.2.1.2.1),
    (u.dot (velocity t (!j))).transfer a (fun _ i=>i.2.1.2.2)⟩⟩,
    ((location t (!j)).cross (velocity t (!j))).transfer a (fun _ i=>
      (spin_iff l w i.1.1.2.1 i.2.1).mp i.1.2.2)⟩

theorem Oriented.nonzero (a : Oriented m t j ℓ r) (l : ℓ≠0) :
    axis t (!j) r.1.pair≠0 := by
  intro n
  exact turns m t j l (a.2.symm.trans (by rw [n,zero_cross]))

end
end Three.PhaseLift
