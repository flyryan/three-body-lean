import CombineShiftsRegular

/-! Applying a further move adds a rank-one derivative and preserves reachability. -/
namespace Three.CombineShifts
noncomputable section
open RealPhase TailFlight TailPair LaunchChart EndJump EndLoop FreeTangent Filter Topology
variable {m : Data} {k d ν : ℝ} {x v z : State}


def Disk (m : Data) (k : ℝ) (x : State) (B : Mat) : Prop :=
  ∃ f : Input → State, AnalyticAt ℝ f 0 ∧ f 0=x ∧ HasFDerivAt f B 0 ∧
    ∀ᶠ u in 𝓝 0, Reach m k x (f u)

theorem start (m : Data) (k : ℝ) (x : State) : Disk m k x 0 :=
  ⟨fun _ => x,analyticAt_const,rfl,hasFDerivAt_const (𝕜:=ℝ) x 0,
    Eventually.of_forall fun _ => Reach.refl m k x⟩

variable {P : Variation m x v} {B : Mat}

theorem add_matrix (e : Ready P k) (L : Row) (B : Mat) :
    (fderiv ℝ P.path (k,0,x)).comp
      ((0 : Input →L[ℝ] ℝ).prod (L.prod B)) = L.smulRight (P.derivative k)+B := by
  apply ContinuousLinearMap.ext
  intro u
  exact e.total (L u) (B u)

theorem append (e : Ready P k) (L : Row) (a : Disk m k x B) :
    Disk m k x (L.smulRight (P.derivative k)+B) := by
  obtain ⟨f,h,c,j,b⟩ := a
  let g : Input → Args := fun u => (k,L u,f u)
  have o : g 0=(k,0,x) := by simp [g,c]
  have v : AnalyticAt ℝ g 0 := analyticAt_const.prod ((L.analyticAt _).prod h)
  have d : HasFDerivAt g ((0 : Input →L[ℝ] ℝ).prod (L.prod B)) 0 :=
    (hasFDerivAt_const (𝕜:=ℝ) k 0).prodMk (L.hasFDerivAt.prodMk j)
  have l : HasFDerivAt P.path (fderiv ℝ P.path (k,0,x)) (g 0) := by
    rw [o]
    exact e.analytic.differentiableAt.hasFDerivAt
  have t : Tendsto g (𝓝 0) (𝓝 (k,0,x)) := o ▸ v.continuousAt
  refine ⟨P.path ∘ g,e.analytic.comp_of_eq v o,?_,?_,?_⟩
  · rw [Function.comp_apply,o]
    exact e.fixed.self_of_nhds
  · rw [←add_matrix e]
    exact l.comp 0 d
  · filter_upwards [b,t.eventually e.valid] with u w a
    exact w.trans a

end
end Three.CombineShifts
