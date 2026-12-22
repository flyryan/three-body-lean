import PhaseResolveFrame

/-! Resolve either assignment of the two axes, including a vanishing altitude in the rotating-base case. -/
namespace Three.PhaseResolve
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ}

lemma normalize (a : x ⋆₃ x=A^2) (p : ℓ ⋆₃ x=0) (k : A≠0) :
    ∃ Y:V ℝ, Y ⋆₃ Y=1 ∧ ℓ ⋆₃ Y=0 ∧ x=A • Y := by
  refine ⟨A⁻¹ • x,?_,by rw [dot_mul,p,mul_zero],(smul_inv_smul₀ k x).symm⟩
  rw [mul_dot,dot_mul,a,pow_two,inv_mul_cancel_left₀ k,inv_mul_cancel₀ k]

theorem axes (l : ℓ≠0) (d : j=false → PhaseAltitude.Direction ℓ e)
    (o : Oriented m t j ℓ r) (a : Lengths m h t j e r A R) :
    ∃ (X Y : V ℝ) (D : ℝ), Basis j ℓ e X Y ∧ width j A D≠0 ∧ R^2=A^2+D^2 ∧
      r.1.pair=(site m t j X Y A D).pair := by
  have k : R^2=A^2+Axial.H t r.1.pair ⋆₃ Axial.H t r.1.pair:=by
    rw [←a.2.2.2.1,sumSquare,a.2.2.1]
  cases j
  · let D:=len (Axial.H t r.1.pair)
    have g : D≠0:=(length_pos_iff _).mpr (o.nonzero l)
    have f : Axial.H t r.1.pair ⋆₃ Axial.H t r.1.pair=D^2:=
      (Real.sq_sqrt (RealPhase.sq_nonneg _)).symm
    obtain ⟨y,u,p,b⟩:=normalize f o.1.1.2 g
    refine ⟨e,y,D,⟨d rfl,u,p,fun _=>rfl⟩,g,by rw [k,f],rebuild (j:=false) (A:=A) (D:=D) (t:=t) ?_ b m⟩
    change B t r.1.pair=A • e
    exact (along_axis l (d rfl) o.1.1.1).trans (congrArg (fun t : ℝ=>t • e) (a.2.2.2.2.1 rfl))
  obtain ⟨y,u,p,b⟩:=normalize (show B t r.1.pair ⋆₃ B t r.1.pair=A^2 from a.2.2.1)
    o.1.1.2 a.1
  let X:=PhaseBearing.pole ℓ
  let D:=X ⋆₃ Axial.H t r.1.pair
  have j:PhaseAltitude.Direction ℓ X:=PhaseBearing.north l
  have f:Axial.H t r.1.pair=D • X:=along_axis l j o.1.1.1
  refine ⟨X,y,D,⟨j,u,p,by simp⟩,a.1,?_,rebuild (j:=true) (A:=A) (D:=D) (t:=t) f b m⟩
  rw [k,f,unit_sq j.1]

end
end Three.PhaseResolve
