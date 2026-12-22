import FreeTangentFinal

/-! The two-end primitive paired with an arbitrary fixed edge vector. -/
namespace Three.FreeImpulse
noncomputable section
open RealPhase PathForce TailKernel TailChart LaunchChart MassForm FreeTangent ImpulseBridge Filter Topology
variable {m : Data} {σ s t : ℝ} {p z : State} {w : Point} {q v : V ℝ} {e : Edge}


def chain (q v : V ℝ) (t : ℝ) : V ℝ := fun i => ImpulseIntegral.pair q v i t

def impulseAt (q v : V ℝ) : V ℝ :=
  let b := ImpulseGeometry.normal v q
  (2/(len v*(b ⋆₃ b))) • b

theorem velocity_ne (f : Clear p) (e : Edge) : edgeAt p.2 e ≠ 0 :=
  (length_pos_iff _).mp (f.1 e)

theorem offset_ne (f : Clear p) (e : Edge) :
    ImpulseGeometry.normal (edgeAt p.2 e) (edgeAt p.1 e) ≠ 0 := by
  let d := (edgeAt p.2 e ⋆₃ edgeAt p.1 e)/(edgeAt p.2 e ⋆₃ edgeAt p.2 e)
  have n := (length_pos_iff _).mp (f.2 (-d) e)
  rw [edge_add,edge_smul,neg_smul,←sub_eq_add_neg] at n
  exact n

theorem chain_end (q v : V ℝ) : chain q v (1/2)=0 :=
  funext fun i => ImpulseIntegral.finish q v i

theorem chain_start (q v : V ℝ) : chain q v 0 = -impulseAt q v := by
  funext i
  simp only [chain,ImpulseIntegral.pair,zero_pow (by decide : (2:ℕ)≠0),
    ImpulseIntegral.start q v (show (1:ℝ)^2=1 by norm_num),
    ImpulseIntegral.start q v (show (-1:ℝ)^2=1 by norm_num),impulseAt,
    Pi.smul_apply,Pi.neg_apply,smul_eq_mul]
  ring

def jet (q v : V ℝ) (t : ℝ) :=
  ImpulseIntegral.F (ImpulseIntegral.u q v 1 t) +
  ImpulseIntegral.F (ImpulseIntegral.u q v (-1) t)

theorem chain_rate (a : v ≠ 0) (b : ImpulseGeometry.normal v q ≠ 0) (t : ℝ) :
    HasDerivAt (chain q v) ((2*t) • jet q v t) t := by
  apply hasDerivAt_pi.mpr
  intro i
  simp only [jet,Pi.smul_apply,Pi.add_apply,smul_eq_mul,mul_add]
  exact (ImpulseIntegral.pulled a b (show (1:ℝ)^2=1 by norm_num) i t).fun_add
    (ImpulseIntegral.pulled a b (show (-1:ℝ)^2=1 by norm_num) i t)

theorem dot_right {f : ℝ → V ℝ} (a : HasDerivAt f q t) (v : V ℝ) :
    HasDerivAt (fun t => f t ⋆₃ v) (q ⋆₃ v) t :=
  (((hasDerivAt_pi.mp a 0).mul_const (v 0)).add
    ((hasDerivAt_pi.mp a 1).mul_const (v 1))).add ((hasDerivAt_pi.mp a 2).mul_const (v 2))

end
end Three.FreeImpulse
