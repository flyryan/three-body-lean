import PhaseBandFinal

/-! Assign a signed level to any ordinarily valid aligned state with the prescribed angular momentum. -/
namespace Three.PhaseWhole
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ}


def whole (m : Data) (ℓ : V ℝ) (t : Edge) (j : Bool) : Set Snapshot :=
  {r | m.Valid r ∧ Oriented m t j ℓ r}

theorem assign (l : ℓ≠0) (v : j=false → PhaseAltitude.Direction ℓ e)
    (a : r∈whole m ℓ t j) : ∃ k, PhaseLift.Test m k ℓ t j e r := by
  have b:=Axial.base_ne a.1 t
  have d:=base_pos b
  let u:= if j then RealPhase.dist r.1.pair t else orientedLength t e r
  let R:=PhasePotential.span t r.1.pair
  have sq:baseSquare t r=u^2:=by
    cases j with
    | false => exact PhaseRoots.square l (v rfl) a.2.1.1
    | true => exact (base_sq t _).symm
  have n:u≠0:=by
    intro f
    have f' : (RealPhase.dist r.1.pair t)^2=0:=(base_sq t _).trans
      (sq.trans (by rw [f,zero_pow (by decide)]))
    exact (pow_ne_zero 2 d.ne') f'
  let k:=speed m t j r-(core m t/u+flank m t/R)
  refine ⟨k,a.2,Lengths.law_zero (u:=u) (v:=R) ?_⟩
  exact ⟨n,(lt_of_lt_of_le d (lower _ _)).ne',sq,(span_sq t _).symm,
    by intro h; simp [u,h],sub_sub_cancel _ _⟩

end
end Three.PhaseWhole
