import ExitFiveFinal

/-! Clear powers of inverse time on the positive half of a local chart. -/
namespace Three.ExitCone
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane 
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h u : Params → Track} {F G : XY → ℝ} {X Y : XY → Point} {P : Phase}


def Cleared (F : XY → ℝ) :=
  ∃ (n : ℕ) (a : XY → ℝ), AnalyticAt ℝ a 0 ∧ ∀ z : XY, 0 < z.1 → a z=z.1^n * F z

lemma ordinary (e : AnalyticAt ℝ F 0) : Cleared F :=
  ⟨0,F,e,fun _ _=>by rw [pow_zero,one_mul]⟩

lemma first (e : AnalyticAt ℝ F 0) :
    Cleared (fun z => z.1⁻¹ * F z) := by
  refine ⟨1,F,e,fun z a=>?_⟩
  rw [pow_one, ←mul_assoc, mul_inv_cancel₀ a.ne',one_mul]

lemma Cleared.add (f : Cleared F) (g : Cleared G) : Cleared (fun z=>F z + G z) := by
  obtain ⟨n,a,u,r⟩:=f
  obtain ⟨j,b,v,s⟩:=g
  have x : AnalyticAt ℝ (fun z:XY=>z.1) 0:=analyticAt_fst
  refine ⟨n+j,_,((x.pow j).mul u).add ((x.pow n).mul v),fun z d=>?_⟩
  simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply,r z d,s z d,pow_add]
  ring

lemma Cleared.mul (f : Cleared F) (g : Cleared G) : Cleared (fun z=>F z * G z) := by
  obtain ⟨n,a,u,r⟩:=f
  obtain ⟨j,b,v,s⟩:=g
  refine ⟨n+j,_,u.mul v,fun z d=>?_⟩
  simp only [Pi.mul_apply,r z d,s z d,pow_add]
  ring

theorem spread (c : Cleared F) (a : ∀ᶠ t in atTop,F (LogShear.sample t 0)=0) :
    ∀ᶠ z in 𝓝 (0:XY),0<z.1 → F z=0 := by
  obtain ⟨n,U,y,k⟩:=c
  have z : ∀ᶠ t in atTop,U (LogShear.sample t 0)=0 := by
    filter_upwards [a] with t e
    have p : 0<(LogShear.sample t 0).1 := by
      simp [LogShear.sample,LogShear.slope,Prod.smul_mk, Real.exp_pos]
    rw [k _ p,e,mul_zero]
  filter_upwards [ExitLog.all y z] with r w p
  exact (mul_eq_zero.mp ((k r p).symm.trans (w p.ne'))).resolve_left (pow_ne_zero n p.ne')

end
end Three.ExitCone
