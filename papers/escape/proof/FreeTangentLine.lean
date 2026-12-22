import MassFormFinal

/-! At zero coupling the divided force is analytic in all launch variables. -/
namespace Three.FreeTangent
noncomputable section
open RealPhase PathForce TailKernel TailChart LaunchChart MassForm Filter Topology
variable {m : Data} {σ t : ℝ} {p z : State} {x y v : Point} {r : J}


def U (σ : ℝ) (p : State) (t : ℝ) := top σ p + t^2 • base σ p

def field (m : Data) (σ : ℝ) (p : State) :=
  R m (top σ p) (drive m 0 (top σ p) (base σ p))

def changeField (m : Data) (σ : ℝ) (p z : State) := fderiv ℝ (field m σ) p z

theorem field_at (m : Data) (s : σ^2=1) (f : Clear p) :
    AnalyticAt ℝ (field m σ) p := by
  have g := f.free s
  have a : AnalyticAt ℝ (top σ) p := top_at analyticAt_id σ
  have b : AnalyticAt ℝ (base σ) p :=
    analyticAt_fst.sub ((show AnalyticAt ℝ (fun _ : State => (4:ℝ)) p from
      analyticAt_const).smul a)
  have h := drive_an m a b (show AnalyticAt ℝ (fun _ : State => (0:ℝ)) p from
    analyticAt_const) g.away
  exact R_an m a h g.away (g.safe m)

theorem near_free (m : Data) (s : σ^2=1) (f : Clear p) :
    ∀ᶠ y in 𝓝 p, TailChart.Free (top σ y) (base σ y) := by
  obtain ⟨_,_,j⟩ := realizes_near m s f
  have e : Tendsto (fun y => ((0,y) : Bundle)) (𝓝 p) (𝓝 (0,p)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [e.eventually j] with y hy
  obtain ⟨H,u,_⟩ := hy
  have eq : H=drive m 0 (top σ y) (base σ y) := by simpa using u.eq
  intro r
  have a := u.safe r
  rw [eq,view_free] at a
  exact a

theorem identity (m : Data) (f : TailChart.Free (top σ p) (base σ p)) (r : J) :
    A m (U σ p r) = A m (top σ p) + (r:ℝ) • view (field m σ p) r := by
  have h : Sol m 0 (top σ p) (base σ p) (drive m 0 (top σ p) (base σ p)) :=
    ⟨f.away,f.safe m, by simp⟩
  have j := h.force r
  rw [view_free] at j
  exact j

theorem U_form (σ : ℝ) (p : State) (t : ℝ) :
    U σ p t=t^2 • p.1 + (σ*(1-4*t^2)) • p.2 := by
  funext i
  simp only [U,top,base,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

end
end Three.FreeTangent
