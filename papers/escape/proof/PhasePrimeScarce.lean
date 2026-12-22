import PhaseSampleFinal

/-! A polynomial missing one aligned point vanishes identically on only finitely many changing levels. -/
namespace Three.PhasePrime
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole PhaseSample
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ} {F : CartesianRing}


def zerosAt (m : Data) (ℓ : V ℝ) (t : Edge) (j : Bool) (e : V ℝ) (F : CartesianRing) :=
  {h | Live m h ℓ t j e ∧ F∈cartEquations (SpinRates.states m h ℓ t j e)}

theorem scarce (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (z : F∉cartEquations (whole m ℓ t j)) (e : V ℝ) : (zerosAt m ℓ t j e F).Finite := by
  by_contra i
  obtain ⟨L,b,k⟩:=Set.Infinite.exists_subset_card_eq i (F.totalDegree+1)
  exact z (propagate (L:=L) l w (fun _ t=>(b t).1) (fun _ t=>(b t).2) (by omega))

lemma axis_direction (l : ℓ≠0) : ∃ e, PhaseAltitude.Direction ℓ e := by
  let x:=Real.sqrt (ℓ ⋆₃ ℓ)
  have n:x≠0:=(Real.sqrt_pos.mpr (Umbilic.pos l)).ne'
  have b:x^2=ℓ ⋆₃ ℓ:=Real.sq_sqrt (Umbilic.pos l).le
  refine ⟨x⁻¹ • ℓ,?_,?_⟩
  · rw [mul_dot,dot_mul,←b,pow_two,inv_mul_cancel_left₀ n,inv_mul_cancel₀ n]
  rw [scaled_cross,cross_self,smul_zero]

theorem plenty (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (j : Bool) : ∃ e, ∀ h:ℝ, 0<h → Live m h ℓ t j e := by
  obtain ⟨e,d⟩:=axis_direction l
  refine ⟨e,fun h p=>?_⟩
  cases j with
  | false => exact (PhaseAltitude.live l w).mpr d
  | true => exact (PhaseOrbitBase.live l w).mpr ((PhaseMinimum.negative m t l).trans p)

end
end Three.PhasePrime
