import PhaseKineticSpin

/-! The unique transverse velocity has the exact inverse-square energy cost. -/
namespace Three.PhaseKinetic
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {a b₀ : ℝ}


def toll (m : Data) (t : Edge) (j : Bool) (ℓ : V ℝ) :=
  (ℓ ⋆₃ ℓ)/(2*mu m t (!j))

lemma toll_pos (m : Data) (t : Edge) (j : Bool) (l : ℓ≠0) : 0<toll m t j ℓ :=
  div_pos (Umbilic.pos l) (mul_pos zero_lt_two (positive _ _ _))

lemma drift_cross (m : Data) (t : Edge) (j : Bool) (n : x≠0) (o : ℓ ⋆₃ x=0) :
    x ×₃ SpinRates.drift x (turn m t j ℓ)=turn m t j ℓ := by
  have h : x ⋆₃ turn m t j ℓ=0:=by rw [turn,dot_mul,dot_comm,o,mul_zero]
  rw [SpinRates.drift,cross_scaled,double_cross,h,zero_smul,sub_zero,
    inv_smul_smul₀ (Umbilic.pos n).ne']

lemma drift_dot (m : Data) (t : Edge) (j : Bool) (ℓ x : V ℝ) :
    ℓ ⋆₃ SpinRates.drift x (turn m t j ℓ)=0 := by
  rw [SpinRates.drift,turn,scaled_cross,dot_mul,dot_mul,dot_comm ℓ (ℓ ×₃ x),cross_dot_l,mul_zero,mul_zero]

lemma drift_sq (m : Data) (t : Edge) (j : Bool) (n : x≠0) (o : ℓ ⋆₃ x=0) :
    let y:=SpinRates.drift x (turn m t j ℓ)
    mu m t (!j)*(y ⋆₃ y)=2*toll m t j ℓ/(x ⋆₃ x) := by
  dsimp only
  have k:=(positive m t (!j)).ne'
  have a:=(Umbilic.pos n).ne'
  rw [SpinRates.drift,turn,scaled_cross,mul_dot,mul_dot,dot_mul,dot_mul,cross_sq,
    o,toll]
  field_simp
  ring

end
end Three.PhaseKinetic
