import EndLoopFinal

/-! A variation at any nearby fixed coupling. The launch derivative is exactly the identity. -/
namespace Three.CombineShifts
noncomputable section
open RealPhase TailFlight TailPair LaunchChart EndJump EndLoop FreeTangent Filter Topology
variable {m : Data} {k d ν : ℝ} {x v z : State}


abbrev Input := Fin 8 → ℝ
abbrev Mat := Input →L[ℝ] State
abbrev Row := Input →L[ℝ] ℝ

structure Ready (P : Variation m x v) (k : ℝ) : Prop where
  analytic : AnalyticAt ℝ P.path (k,0,x)
  change : HasDerivAt (fun b => P.path (k,b,x)) (P.derivative k) 0
  fixed : ∀ᶠ z in 𝓝 x, P.path (k,0,z)=z
  valid : ∀ᶠ a in 𝓝 ((k,0,x) : Args), Reach m a.1 a.2.2 (P.path a)

theorem ready (P : Variation m x v) : ∀ᶠ k in 𝓝 (0:ℝ), Ready P k := by
  have t : Tendsto (fun k : ℝ => ((k,0,x) : Args)) (𝓝 0) (𝓝 (0,0,x)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have a : Tendsto (fun k : ℝ => ((k,x) : Bundle)) (𝓝 0) (𝓝 (0,x)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [t.eventually P.analytic.eventually_analyticAt,P.change,
    a.eventually P.fixes.eventually_nhds,t.eventually P.physical.eventually_nhds]
    with k h d f e
  have u : Tendsto (fun z => ((k,z) : Bundle)) (𝓝 x) (𝓝 (k,x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact ⟨h,d,u.eventually f,e⟩

variable {P : Variation m x v}

theorem Ready.one (u : Ready P k) :
    fderiv ℝ P.path (k,0,x) (0,1,0)=P.derivative k := by
  have d : HasDerivAt (fun b : ℝ => ((k,b,x) : Args)) (0,1,0) 0 :=
    (hasDerivAt_const (0:ℝ) k).prodMk ((hasDerivAt_id' 0).prodMk (hasDerivAt_const _ x))
  exact (u.analytic.differentiableAt.hasFDerivAt.comp_hasDerivAt
    (f:=fun b : ℝ => ((k,b,x) : Args)) 0 d).unique u.change

theorem Ready.launch (u : Ready P k) (z : State) :
    fderiv ℝ P.path (k,0,x) (0,0,z)=z := by
  let g : ℝ → State := fun t => x+t • z
  let f : ℝ → Args := fun t => (k,0,g t)
  have a : g 0=x := by simp [g]
  have d : HasDerivAt g z 0 := travel x z
  have n : Tendsto g (𝓝 0) (𝓝 x) := a ▸ d.continuousAt
  have w : HasDerivAt f (0,0,z) 0 :=
    (hasDerivAt_const (0:ℝ) k).prodMk ((hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk d)
  have j : HasFDerivAt P.path (fderiv ℝ P.path (k,0,x)) (f 0) := by
    rw [show f 0=(k,0,x) by simp [f,a]]
    exact u.analytic.differentiableAt.hasFDerivAt
  exact (j.comp_hasDerivAt 0 w).unique (d.congr_of_eventuallyEq (n.eventually u.fixed))

theorem Ready.total (u : Ready P k) (a : ℝ) (z : State) :
    fderiv ℝ P.path (k,0,x) (0,a,z)=a • P.derivative k+z := by
  have e : ((0,a,z) : Args)=a • ((0,1,0) : Args) + ((0,0,z) : Args) := by
    simp [Prod.smul_mk,Prod.mk_add_mk]
  rw [e,map_add,map_smul,u.one,u.launch]

end
end Three.CombineShifts
