import PhasePriceFinal

/-! Construct signed base and altitude parameters with the required positive physical distances. -/
namespace Three.PhaseAttain
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseRegion PhaseMinimum PhasePrice 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {u v₀ J C D₀ : ℝ}

lemma plane (m : Data) (t : Edge) (l : ℓ≠0) (d : Basis j ℓ e X Y)
    (a : A≠0) (g : R^2=A^2+D^2) :
    let P:=site m t j X Y A D
    Layout m t j ℓ (Place.bearing t P.pair) P ∧ baseSquare t (P,P)=A^2 ∧
      sumSquare t (P,P)=R^2 ∧ (j=false → orientedLength t e (P,P)=A) := by
  have s:=PhaseLaunch.squares m t d A D
  have k:=PhaseLaunch.aligned m t d A D
  have n:B t (site m t j X Y A D).pair≠0:=by
    intro i
    have f:=s.1
    rw [i,zero_dot] at f
    exact (sq_pos_of_ne_zero a).ne f
  refine ⟨⟨(Triple.admissible _).mp (PhasePotential.apart n (perp l k)),
    m.body_centered _,k,fun _=>rfl⟩,s.1,?_,?_⟩
  · exact (congrArg₂ (·+·) s.1 s.2).trans g.symm
  rintro rfl
  have b:B t (site m t false X Y A D).pair=A • X:=PhaseResolve.fixed m t false X Y A D
  change e ⋆₃ B t (site m t false X Y A D).pair=A
  rw [b,←d.2.2.2 rfl,dot_mul,d.1.1,mul_one]

end
end Three.PhaseAttain
