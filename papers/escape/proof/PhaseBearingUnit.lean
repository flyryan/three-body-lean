import PhaseAltitudeFinal

/-! Normalize the two possible directed bases without choosing coordinates. -/
namespace Three.PhaseBearing
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseMinimum PhaseAltitude
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}

def pole (ℓ : V ℝ) : V ℝ := (len ℓ)⁻¹ • ℓ

theorem north (l : ℓ≠0) : Direction ℓ (pole ℓ) := by
  have a:=(length_pos_iff ℓ).mpr l
  have b:len ℓ*len ℓ=ℓ ⋆₃ ℓ:=Real.mul_self_sqrt (RealPhase.sq_nonneg _)
  refine ⟨?_,by rw [pole,scaled_cross,cross_self,smul_zero]⟩
  rw [pole,mul_dot,dot_mul,←b,inv_mul_cancel_left₀ a,inv_mul_cancel₀ a]

lemma opposite (d : Direction ℓ e) : Direction ℓ (-e) := by
  rw [←neg_one_smul ℝ e]
  constructor
  · rw [mul_dot,dot_mul,d.1];norm_num
  rw [scaled_cross,d.2,smul_zero]

theorem directions (l : ℓ≠0) : Direction ℓ e ↔ e=pole ℓ ∨ e= -pole ℓ := by
  refine ⟨?_,fun d=>d.elim (fun a=>a.symm ▸ north l) (fun a=>a.symm ▸ opposite (north l))⟩
  intro d
  obtain ⟨c,k⟩:=PhaseExclusion.multiple l d.2
  have s:e=(c*len ℓ) • pole ℓ:=by
    rw [pole,smul_smul,mul_assoc,mul_inv_cancel₀ ((length_pos_iff ℓ).mpr l),mul_one,←k]
  have a:=d.1
  rw [s,mul_dot,dot_mul,(north l).1,mul_one,←sq] at a
  rcases sq_eq_one_iff.mp a with v|v
  · exact .inl (by rw [s,v,one_smul])
  exact .inr (by rw [s,v,neg_one_smul])

lemma different (d : Direction ℓ e) : e≠ -e := by
  intro f
  have a:=(congrArg (fun x=>e ⋆₃ x) f)
  change e ⋆₃ e=e ⋆₃ -e at a
  rw [←neg_one_smul ℝ e,dot_mul,d.1] at a
  norm_num at a

end
end Three.PhaseBearing
