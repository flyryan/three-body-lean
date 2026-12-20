import TailChartModel

/-! Analytic dependence on the coupling, limiting velocity and intercept. -/
namespace Three.TailChart
noncomputable section
open RealPhase PathForce TailKernel Filter Topology
variable {m : Data} {a b : Point} {k : ℝ} {H : Track}

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {t : Y}
  {u v : Y → Point} {c : Y → ℝ} {h : Y → Track}

theorem drive_an (m : Data) (p : AnalyticAt ℝ u t) (q : AnalyticAt ℝ v t)
    (d : AnalyticAt ℝ c t) (n : Apart (u t)) :
    AnalyticAt ℝ (fun y => drive m (c y) (u y) (v y)) t := by
  apply build
  intro i
  have r : AnalyticAt ℝ (fun _ : Y => coordR) t := analyticAt_const
  have l : AnalyticAt ℝ (fun _ : Y => logR) t := analyticAt_const
  have two : AnalyticAt ℝ (fun _ : Y => (2:ℝ)) t := analyticAt_const
  have s := coord ((PathForce.analytic m n).comp_of_eq p rfl) i
  exact ((coord q i).smul r).add (((two.mul d).mul s).smul l)

theorem state_an (p : AnalyticAt ℝ u t) (q : AnalyticAt ℝ h t) :
    AnalyticAt ℝ (fun y => state (u y) (h y)) t := by
  have r : AnalyticAt ℝ (fun _ : Y => coordR) t := analyticAt_const
  exact move_at (promote_at p) q r

theorem R_an (m : Data) (p : AnalyticAt ℝ u t) (q : AnalyticAt ℝ h t)
    (n : Apart (u t)) (s : Safe (state (u t) (h t))) :
    AnalyticAt ℝ (fun y => R m (u y) (h y)) t := by
  have r : AnalyticAt ℝ (fun _ : Y => coordR) t := analyticAt_const
  exact secant_at m (promote_at p) q r (safe_promote n) s

def datum (m : Data) (p : Params) := drive m p.1 p.2.1 p.2.2

structure Branch (m : Data) (a b : Point) (h : Params → Track) : Prop where
  analytic : AnalyticAt ℝ h (0,a,b)
  initial : h (0,a,b) = drive m 0 a b
  solutions : ∀ᶠ p in 𝓝 ((0,a,b) : Params), Sol m p.1 p.2.1 p.2.2 (h p)
  unique : ∀ᶠ z in 𝓝 (((0,a,b) : Params),drive m 0 a b),
    Sol m z.1.1 z.1.2.1 z.1.2.2 z.2 → z.2 = h z.1

theorem solve (m : Data) (d : Free a b) : ∃ h : Params → Track, Branch m a b h := by
  let x : Params := (0,a,b)
  let B := datum m
  let F : Params × Track → Track := fun z => L (R m z.1.2.1 z.2)
  have g : AnalyticAt ℝ B x :=
    drive_an m (analyticAt_fst.comp analyticAt_snd) (analyticAt_snd.comp analyticAt_snd)
      analyticAt_fst d.away
  have u : AnalyticAt ℝ (fun z : Params × Track => z.1.2.1) (x, B x) :=
    analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)
  have k : AnalyticAt ℝ F (x,B x) :=
    L_at (R_an m u analyticAt_snd d.away (d.safe m))
  obtain ⟨h,e,s,j,y⟩ := ImplicitAnalytic.small g analyticAt_fst rfl k
  refine ⟨h,e,s,?_,y.mono fun z w r => w r.eq⟩
  have l : AnalyticAt ℝ (fun p : Params => p.2.1) x := analyticAt_fst.comp analyticAt_snd
  have n : Safe (state x.2.1 (h x)) := by rw [s]; exact d.safe m
  have w := (state_an l e).continuousAt.eventually (safe_open n)
  have v := (promote_at (X:=J) l).continuousAt.eventually (safe_open (safe_promote d.away))
  filter_upwards [j,w,v] with z eq ns vs
  have vz := vs 0
  rw [view_promote] at vz
  exact ⟨vz,ns,eq⟩

end
end Three.TailChart
