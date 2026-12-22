import PhaseOrbitBaseGeometry

/-! The critical bound is attained. Any greater energy permits a changing shape. -/
namespace Three.PhaseOrbitBase
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseMinimum 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}


theorem nonempty (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t)) :
    (SpinRates.states m h ℓ t true e).Nonempty ↔ threshold m t ℓ≤h := by
  constructor
  · rintro ⟨r,i⟩
    exact necessary l w i
  intro g
  obtain ⟨P,k,a,f⟩:=design m t ℓ e (size_pos m t l)
  have y:=at_midpoint l w k a f h
  have u:=sub_nonneg.mpr g
  have z:=_root_.sq_nonneg (size m t ℓ)
  have d:toll m t true ℓ≤capacity m t true h P:=
    sub_nonneg.mp (by rw [y];exact mul_nonneg u z)
  obtain ⟨U,i⟩:=(PhaseBarrier.positions (j:=true) (e:=e) (P:=P) (h:=h) l w).mpr ⟨k,d⟩
  exact ⟨(P,U),i⟩

theorem departing (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (g : threshold m t ℓ<h) (e : V ℝ) :
    ∃ P, Axial.H t P.pair=0 ∧ RealPhase.dist P.pair t=size m t ℓ ∧
      ∃ F : ℝ→Triple, Function.Injective F ∧
      ∀ x, Realized m (SpinRates.states m h ℓ t true e) P (F x) ∧ Axial.H t (F x).pair≠0 := by
  obtain ⟨P,k,a,f⟩:=design m t ℓ e (size_pos m t l)
  have y:=at_midpoint l w k a f h
  have d : toll m t true ℓ<capacity m t true h P:=sub_pos.mp
    (y.symm ▸ mul_pos (sub_pos.mpr g) (pow_pos (size_pos m t l) 2))
  obtain ⟨F,i,z⟩:=continuum l w k d
  exact ⟨P,f,a,F,i,fun x=>⟨(launches l w).mpr (z x).1,(z x).2⟩⟩

theorem live (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t)) :
    PhaseRegion.Live m h ℓ t true e ↔ threshold m t ℓ<h := by
  constructor
  · rintro ⟨r,i,k⟩
    apply lt_of_le_of_ne (necessary l w i)
    rintro rfl
    exact (PhaseMinimum.euler l w i).1 k
  intro g
  obtain ⟨P,_,_,F,_,n⟩:=departing l w g e
  exact ⟨(P,F 0),(launches l w).mp (n 0).1,.inr (n 0).2⟩

end
end Three.PhaseOrbitBase
