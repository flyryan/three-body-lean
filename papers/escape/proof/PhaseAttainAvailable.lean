import PhaseAttainGeometry

/-! A real tuple at the two prescribed signed lengths has enough kinetic energy for the fixed angular momentum. -/
namespace Three.PhaseAttain
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseRegion PhaseMinimum PhasePrice 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {u v₀ J C D₀ : ℝ}

lemma arrange (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (d : Basis j ℓ e X Y) (q : Pay j (core m t) (flank m t) (toll m t j ℓ) h A R) :
    let k:=actual m t h A R
    let J:=toll m t j ℓ
    ∃ P, Layout m t j ℓ (Place.bearing t P.pair) P ∧
      baseSquare t (P,P)=A^2 ∧ sumSquare t (P,P)=R^2 ∧
      (j=false → orientedLength t e (P,P)=A) ∧
      J≤capacity m t j k P ∧
      (J/rho j A R < h+core m t/A+flank m t/R → J<capacity m t j k P) := by
  obtain ⟨a,n,z,p,f⟩:=q
  let D:=Real.sqrt (R^2-A^2)
  have hD:R^2=A^2+D^2:=by
    rw [show D^2=_ from Real.sq_sqrt (sub_nonneg.mpr z)]
    ring
  let P:=site m t j X Y A D
  obtain ⟨K,i,u,y⟩:=plane m t l d a hD
  have v:RealPhase.dist P.pair t=|A|:=(sq_eq_sq₀ (d_nn _ _) (abs_nonneg A)).mp
    ((base_sq t _).trans (i.trans (sq_abs A).symm))
  have b:span t P.pair=|R|:=(sq_eq_sq₀ (s_nn _ _) (abs_nonneg R)).mp
    ((span_sq t _).trans (u.trans (sq_abs R).symm))
  have g:capacity m t j (actual m t h A R) P=(h+core m t/A+flank m t/R)*rho j A R:=by
    rw [capacity,PhasePrice.squared j t P i u,PhasePrice.actual,
      PhasePotential.value w (P:=P) K.2.1 (perp l K.2.2.1),v,b]
    ring
  refine ⟨P,K,i,u,y,?_,?_⟩
  · rw [g]
    exact (div_le_iff₀ p).mp f
  rw [g]
  exact (div_lt_iff₀ p).mp

end
end Three.PhaseAttain
