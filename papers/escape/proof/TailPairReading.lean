import TailPairChart

/-! The common observation rule for arbitrary functions analytic at the limiting state. -/
namespace Three.TailPair
noncomputable section
open RealPhase TailKernel TailChart TailFlight PathForce Filter Topology
variable {m : Data} {a b : Point} {k T s : ℝ} {H : Track}

variable {G : XY → ℝ} {f g : ℝ → ℝ} {H' : Track}

theorem on_exp (s t : ℝ) : input s (Real.exp t) = LogShear.sample t s := by
  simp [input,LogShear.sample,LogShear.slope,Real.exp_neg,Prod.smul_mk]

theorem encode (h : AnalyticAt ℝ G 0)
    (w : ∀ᶠ t in atTop, G (input 0 t) = f t)
    (v : ∀ᶠ t in atTop, G (input s t) = g t) :
    EndShift.pair s f g := by
  refine ⟨fun j t => G (input j t), ⟨0,G,h,fun j => ?_⟩, w.and v⟩
  exact Eventually.of_forall fun t => by simp only [on_exp,pow_zero,one_mul]

def normalized (m : Data) (k : ℝ) (a : Point) (H : Track) (T : ℝ) : State :=
  (view (state a H) (spot T),vel m k a H T)

theorem read (u : Sol m k a b H) (v : Sol m k a (alter m k a b s) H')
    {g : XY × State → ℝ} (h : AnalyticAt ℝ g (0,a,a)) :
    EndShift.pair s
      (fun t => g (input 0 t, normalized m k a H t))
      (fun t => g (input s t, normalized m k a H' t)) := by
  obtain ⟨r,p⟩ := TailChart.solve m (free_zero u.away)
  let F (x : XY) := (x,wrap m k a b r x)
  have c : AnalyticAt ℝ F 0 := analyticAt_id.prod (wrap_an p u.away k b)
  have e : F 0 = (0,a,a) := by simp [F,wrap_zero p]
  apply encode (h.comp_of_eq c e)
  · filter_upwards [end_zero p u] with t w
    simp only [Function.comp_apply,F,w,normalized]
  · filter_upwards [end_eval p v] with t w
    simp only [Function.comp_apply,F,w,normalized]

theorem dist_an {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {x : Y} {u : Y → Point} (p : AnalyticAt ℝ u x) (n : Apart (u x)) (e : Edge) :
    AnalyticAt ℝ (fun y => dist (u y) e) x := by
  have w := rad_at (promote_at (X:=Unit) p) (safe_promote n) e
  have c := ((ContinuousMap.evalCLM (M:=ℝ) ℝ ()).analyticAt _).comp w
  apply c.congr
  exact Eventually.of_forall fun y => by
    change radius (promote (u y)) e () = _
    rw [radius_value,view_promote]

theorem congr_pair (q : EndShift.pair s f g) {F G : ℝ → ℝ}
    (a : f =ᶠ[atTop] F) (b : g =ᶠ[atTop] G) : EndShift.pair s F G := by
  obtain ⟨p,u,h⟩ := q
  exact ⟨p,u, (h.and (a.and b)).mono fun _ j =>
    ⟨j.1.1.trans j.2.1,j.1.2.trans j.2.2⟩⟩

end
end Three.TailPair
