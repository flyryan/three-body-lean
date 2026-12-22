import ExitFormFinal

/-! On the regular locus the product cancels each projected inverse square. -/
namespace Three.ExitObservable
noncomputable section
open RealPhase ExitWave ExitPlane ExitLine ExitKernel ExitAngle ExitImpulse ExitSensor ExitColumn ExitForm
variable {v b q : Point} {m : Data} {d s t δ g : ℝ} {f k : Point → Point → ℝ}
  {M : Observe} {i : Edge}


lemma column (m : Data) (v : Point) (g : ℝ) (M : Observe) (i : Edge)
    {x : Point} (r : ExitImpulse.regular v x) :
    product v x * M (act m v g i (piece v x i)) =
      product v x * (size v x i)⁻¹ * M (act m v g i (edgeAt v i)) +
      other v x i * tilt v x i * M (act m v g i (impact v i x)) := by
  have u : product v x * (liftSq v x i)⁻¹ = other v x i := by
    rw [ExitSensor.remove v x i, mul_assoc, mul_inv_cancel₀ (r i).ne',mul_one]
  simp only [piece, beta, map_add, map_smul, smul_eq_mul]
  rw [←u]
  ring

lemma single (e : 0<d) (m : Data) (v : Point) (g : ℝ) (M : Observe) (i : Edge) :
    Rep d v (fun x _=> product v x * M (act m v g i (piece v x i))) := by
  let l : Observe := (M.comp (act m v g i)).comp (impact v i)
  have y : Rep d v (fun x _=> tilt v x i) := by
    simp only [tilt,div_eq_mul_inv]
    exact (ExitForm.const e v 1).sub ((ExitForm.pos e v (moment v i)).mul (ExitForm.inverse e v i))
  have a := ((common e v).mul (ExitForm.inverse e v i)).mul
    (ExitForm.const e v (M (act m v g i (edgeAt v i))))
  have b := ((rest e v i).mul y).mul (ExitForm.pos e v l)
  exact (a.add b).congr fun _ _ r => (column m v g M i r).symm

lemma field (e : 0<d) (m : Data) (v : Point) (g : ℝ) (M : Observe) :
    Rep d v (fun x _=> product v x * M (ExitImpulse.U m v g x)) := by
  simp only [ExitImpulse.U,tri,map_add,mul_add]
  exact ((single e m v g M .x).add (single e m v g M .y)).add (single e m v g M .z)

end
end Three.ExitObservable
