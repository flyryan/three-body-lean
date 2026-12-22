import PhaseBaseEnergySector

/-! A disconnected energy set for unit coefficients at source energy minus two. -/
namespace Three.PhaseBaseEnergy
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseRegion PhaseMinimum PhasePrice PhaseSpectrum PhaseWindow
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {u v₀ J C D₀ : ℝ} {d δ K : ℝ}

lemma separated (q : 0<δ) :
    PhaseWindow.Lower 1 4 1 (-2) δ ↔ 1≤δ ∧ δ≤2 := by
  let u:=PhaseWindow.peak 1 1 (δ/4)
  constructor
  · rintro (a|a|a)
    · rw [div_one] at a
      constructor
      · by_contra! b
        linarith only [a,mul_pos (sub_pos.mpr b) (show 0<2-δ by linarith only [b])]
      by_contra! b
      linarith only [a,mul_pos (show 0<δ-1 by linarith only [b]) (sub_pos.mpr b)]
    · change 1*u^2≤ -2-δ+1*u at a
      linarith only [a,q,_root_.sq_nonneg (u-1/2)]
    linarith only [a,q,_root_.sq_nonneg (δ/(1+4))]
  rintro ⟨a,b⟩
  left
  rw [div_one]
  linarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]

theorem interval (a : core m t=1) (b : flank m t=4) (u : toll m t true ℓ=1) :
    Permitted m t ℓ (-2) k ↔ k= -2 ∨ -6≤k ∧ k≤ -4 := by
  rw [Permitted,a,b,u]
  apply or_congr_right
  constructor
  · rintro ⟨p,q⟩
    obtain ⟨i,z⟩:=(separated (half_pos (sub_pos.mpr p))).mp q
    constructor <;> linarith only [i,z]
  rintro ⟨p,q⟩
  have k' : k< -2:=by linarith only [q]
  exact ⟨k',(separated (half_pos (sub_pos.mpr k'))).mpr
    ⟨by linarith only [q],by linarith only [p]⟩⟩

end
end Three.PhaseBaseEnergy
