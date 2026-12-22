import PhaseSpectrumFinal

/-! At a prescribed doubled side, a sufficiently short base overcomes any fixed energy deficit. -/
namespace Three.PhaseHalf
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseRegion PhaseMinimum PhasePrice PhaseSpectrum 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {u v₀ J C D₀ : ℝ} {d δ K : ℝ}

theorem short (h : ℝ) (a : 0<c) (b : 0<J) (s : 0<R) (δ : ℝ) :
    ∃ A : ℝ, 0<A ∧ A≤R/2 ∧ J/(R^2-A^2)<h+c/A-δ := by
  let M:=J/(R^2/2)+|h|+|δ|+1
  have z:0<R^2/2:=half_pos (pow_pos s 2)
  have u:0<M:=by
    unfold M
    exact add_pos (add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (div_pos b z) (abs_nonneg h))
      (abs_nonneg δ)) zero_lt_one
  let A:=min (R/2) (c/M)
  have v:0<A:=lt_min (half_pos s) (div_pos a u)
  have g:A≤R/2:=min_le_left _ _
  have y:A≤c/M:=min_le_right _ _
  have i:M≤c/A:=(le_div_iff₀ v).mpr (by rw [mul_comm];exact (le_div_iff₀ u).mp y)
  have n:R^2/2≤R^2-A^2:=by
    have f:=pow_le_pow_left₀ v.le g 2
    linarith only [f,z]
  refine ⟨A,v,g,lt_of_le_of_lt (div_le_div_of_nonneg_left b.le z n) ?_⟩
  dsimp only [M] at i
  linarith only [i,neg_le_abs h,le_abs_self δ]

end
end Three.PhaseHalf
