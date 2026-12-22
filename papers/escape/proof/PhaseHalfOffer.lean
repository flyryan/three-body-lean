import PhaseHalfShort

/-! Every positive half-deficit is attained at strict angular surplus in the original base orientation. -/
namespace Three.PhaseHalf
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseRegion PhaseMinimum PhasePrice PhaseSpectrum 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {u v₀ J C D₀ : ℝ} {d δ K : ℝ}

theorem lower (h : ℝ) (a : 0<c) (b : 0<d) (j₀ : 0<J) (q : 0<δ) :
    ∃ A R : ℝ, Pay false c d J h A R ∧ 0<A ∧ R<0 ∧
      shift c d h A R=h-2*δ ∧ J/rho false A R<h+c/A+d/R := by
  let Y:=d/δ
  have y:0<Y:=div_pos b q
  have z:d/Y=δ:=div_div_cancel₀ b.ne'
  obtain ⟨A,p,g,n⟩:=short h a j₀ y δ
  have u:A^2<(-Y)^2:=by
    rw [neg_sq]
    exact pow_lt_pow_left₀ (g.trans_lt (half_lt_self y)) p.le (by decide)
  have f : J/rho false A (-Y)<h+c/A+d/(-Y):=by
    change J/((-Y)^2-A^2)<h+c/A+d/(-Y)
    rw [neg_sq,div_neg,z,←sub_eq_add_neg]
    exact n
  refine ⟨A,-Y,⟨p.ne',neg_ne_zero.mpr y.ne',u.le,sub_pos.mpr u,f.le⟩,p,neg_lt_zero.mpr y,?_,f⟩
  rw [PhaseSpectrum.shift,abs_of_pos p,abs_neg,abs_of_pos y,div_neg,z]
  ring

end
end Three.PhaseHalf
