import PhaseAttainAvailable

/-! Choose a changing start whenever the angular inequality is strict. -/
namespace Three.PhaseAttain
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseRegion PhaseMinimum PhasePrice 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {u v₀ J C D₀ : ℝ}

lemma choose (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (i : Layout m t j ℓ e P)
    (p : toll m t j ℓ≤capacity m t j k P) :
    ∃ U, (P,U)∈SpinRates.states m k ℓ t j e ∧
      (toll m t j ℓ<capacity m t j k P → PhaseRegion.Active t (P,U)) := by
  rcases p.eq_or_lt with h|h
  · obtain ⟨U,a⟩:=(PhaseBarrier.positions l w).mpr ⟨i,h.le⟩
    exact ⟨U,a,fun b=>(h.not_lt b).elim⟩
  obtain ⟨F,_,a⟩:=PhaseBarrier.continuum l w i h
  refine ⟨F 0,(a 0).1,fun _=>?_⟩
  cases j
  · exact PhaseAltitude.active l w (a 0).1
  exact .inr (a 0).2

lemma induced (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (i : (P,U)∈SpinRates.states m (actual m t h A R) ℓ t j z)
    (a : A≠0) (b : R≠0) (f : baseSquare t (P,P)=A^2) (g : sumSquare t (P,P)=R^2)
    (d : j=false → orientedLength t e (P,P)=A) :
    Lengths m h t j e (P,U) A R := by
  have v:RealPhase.dist P.pair t=|A|:=(sq_eq_sq₀ (d_nn _ _) (abs_nonneg A)).mp
    ((base_sq t _).trans (f.trans (sq_abs A).symm))
  have k:span t P.pair=|R|:=(sq_eq_sq₀ (s_nn _ _) (abs_nonneg R)).mp
    ((span_sq t _).trans (g.trans (sq_abs R).symm))
  have q:=(PhaseLift.physical l w i).2.2.2.2.2
  change speed m t j (P,U)-actual m t h A R=core m t/RealPhase.dist P.pair t+flank m t/span t P.pair at q
  rw [v,k,PhasePrice.actual] at q
  exact ⟨a,b,f,g,d,by linarith only [q]⟩

end
end Three.PhaseAttain
