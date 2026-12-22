import ScaleScalarCases

/-! The two exact angular momenta and energy bounds at explicit scales. -/
namespace Three.ScaleScalar
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set
open MvPolynomial Sampled ScaleRay ScaleField ImpulseBridge
variable {K : Subfield ℝ} {m : Data} {n : ℕ} {c : Fin n → ℝ}
  {q v : Point} {x : ℝ}
open ImpulseSpan
theorem energy₁ (x : ℝ) :
    first.energy (first.body (points 1)) (first.body (x • speeds)) = x^2*(49/20)-41/30 := by
  rw [energy,body_scale,kin,kinetic₁,binding₁]

theorem energy₂ (x : ℝ) :
    second.energy (second.body (points 2)) (second.body (x • speeds)) = x^2*(403/80)-31/8 := by
  rw [energy,body_scale,kin,kinetic₂,binding₂]

theorem angular₁ (x : ℝ) :
    first.angular (first.body (points 1)) (first.body (x • speeds)) = x • ![36/5,0,3] := by
  rw [body_scale,←unit3 (first.body (points 1)),ang,one_mul]
  congr 1
  funext i
  fin_cases i <;> norm_num [angular,body,first,mass,qx,qy,vx,vy,cross]

theorem angular₂ (x : ℝ) :
    second.angular (second.body (points 2)) (second.body (x • speeds)) = x • ![30,-9,73/5] := by
  rw [body_scale,←unit3 (second.body (points 2)),ang,one_mul]
  congr 1
  funext i
  fin_cases i <;> norm_num [angular,body,second,mass,qx,qy,vx,vy,cross]

theorem windows :
    let H := first.energy (first.body (points 1)) (first.body (factor • speeds))
    let K := second.energy (second.body (points 2)) (second.body (factor • speeds))
    (-1.27 < H ∧ H < -1.24) ∧ (-3.68 < K ∧ K < -3.62) := by
  dsimp only
  rw [energy₁,energy₂]
  obtain ⟨a,b⟩ := decimal
  have i := pow_lt_pow_left₀ a (by norm_num) (show 2 ≠ (0:ℕ) by decide)
  have j := pow_lt_pow_left₀ b (by linarith) (show 2 ≠ (0:ℕ) by decide)
  constructor <;> constructor <;> linarith

theorem rising (h : 1 < x) :
    13/12 < first.energy (first.body (points 1)) (first.body (x • speeds)) ∧
    93/80 < second.energy (second.body (points 2)) (second.body (x • speeds)) := by
  rw [energy₁,energy₂]
  have i := pow_lt_pow_left₀ h zero_le_one (show 2 ≠ (0:ℕ) by decide)
  constructor <;> linarith

end
end Three.ScaleScalar
