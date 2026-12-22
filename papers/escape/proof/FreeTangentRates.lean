import FreeTangentRead

/-! Boundary rates of the two moment primitives. -/
namespace Three.FreeTangent
noncomputable section
open RealPhase PathForce TailKernel TailChart LaunchChart MassForm Filter Topology
variable {m : Data} {σ t : ℝ} {p z : State} {x y v : Point} {r : J}


theorem momentum_rate (σ : ℝ) (a : Point) (h : Track) (r : J) :
    HasDerivAt (momentum σ a h)
      ((-2*σ*(r:ℝ)) • (a+(r:ℝ) • view h r)) (r:ℝ) := by
  have d := ((hasDerivAt_id' (r:ℝ)).pow 2).smul_const a
  have g := (d.add ((M_rate h r).const_smul (2:ℝ))).const_smul (-σ)
  convert! g using 1
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  norm_num
  ring

theorem position_rate (a : Point) (h : Track) (r : J) :
    HasDerivAt (position a h) ((2*(1-4*(r:ℝ)^2)) • view h r) (r:ℝ) := by
  have d := ((P_rate h r).sub ((M_rate h r).const_smul (4:ℝ))).const_smul (2:ℝ)
  have g := d.const_add ((2*Real.log (1/2)) • a)
  convert! g using 1
  funext i
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem tangent_snd (m : Data) (s : σ^2=1) (g : Clear p) (z : State) (r : J) :
    HasDerivAt (fun t => (tangent m σ p z t).2)
      ((-2*σ*(r:ℝ)) • jac m (U σ p r) (U σ z r)) (r:ℝ) := by
  rw [rate_identity m s g]
  exact momentum_rate σ _ _ r

theorem tangent_fst (m : Data) (s : σ^2=1) (g : Clear p) (x : Point)
    (r : J) (n : (r:ℝ)≠0) :
    HasDerivAt (fun t => (tangent m σ p (x,0) t).1)
      ((2*(r:ℝ)*(1-4*(r:ℝ)^2)) • jac m (U σ p r) x) (r:ℝ) := by
  have k := rate_identity m s g (x,0) r
  rw [U_form σ (x,0)] at k
  simp only [top,smul_zero,add_zero,map_zero,zero_add,map_smul] at k
  have e : view (changeField m σ p (x,0)) r = (r:ℝ) • jac m (U σ p r) x := by
    apply smul_right_injective _ n
    dsimp only
    rw [smul_smul,← sq]
    exact k.symm
  have h := position_rate (jac m (top σ p) (top σ (x,0))) (changeField m σ p (x,0)) r
  rw [e,smul_smul,mul_right_comm (2:ℝ)] at h
  exact h

end
end Three.FreeTangent
