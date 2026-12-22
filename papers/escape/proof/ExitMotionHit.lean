import ExitRareFinal

/-! One-sided entry needs only pairwise separation. -/
namespace Three.ExitMotion
noncomputable section
open RealPhase
open Filter Topology Set PathForce TailKernel TailChart TailFlight TailPair LaunchChart ExitPlane ExitEntry ExitSpeed
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {x : State} {I : Set ℝ} {z : ℝ → State} {d s₀ : ℝ} {J : Set ℝ} {y : ℝ→State}

def Hit (m : Data) (z : Bundle) : Prop :=
  ∃ a b H,Sol m z.1 a b H ∧ entry m z.1 a b H 1=z.2

theorem neighborhood (m : Data) (a : Apart v) :
    ∀ᶠ z in 𝓝 ((0,point v) : Bundle),Hit m z := by
  let x:=point v
  have p : TailChart.Free (top 1 x) (base 1 x) := by
    simpa [x,point,base,top] using free_zero a
  obtain ⟨c,y,r⟩:=forward_side m p
  let o : Bundle := (0,x)
  let C : Bundle × State → State := fun z=> -c (z.1.1,z.2)
  have d : AnalyticAt ℝ (fun z : Bundle × State=>(z.1.1,z.2)) (o,x) :=
    (analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd
  have e : AnalyticAt ℝ C (o,x):=(y.comp_of_eq d rfl).neg
  obtain ⟨w,b,j,l,_⟩:=ImplicitAnalytic.small (x:=o) analyticAt_snd analyticAt_fst rfl e
  have t : Tendsto (fun z:Bundle=>(z.1,w z)) (𝓝 o) (𝓝 o):=by
    have u:=(analyticAt_fst.prod b).continuousAt.tendsto
    simpa only [j] using u
  filter_upwards [t.eventually r,l] with z u i
  obtain ⟨H,h,mh⟩:=u
  refine ⟨_,_,H,h,?_⟩
  rw [entry_eq (one_pow _),mh]
  change w z=z.2+z.1 • (-c (z.1,w z)) at i
  rw [smul_neg] at i
  exact eq_sub_iff_add_eq.mp (by simpa [sub_eq_add_neg] using i)


end
end Three.ExitMotion
