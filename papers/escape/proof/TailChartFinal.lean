import TailChartRescale

/-! Every solution near its end is read from the same analytic function at zero. -/
namespace Three.TailChart
noncomputable section
open RealPhase PathForce TailKernel Filter Topology
variable {m : Data} {a b : Point} {k : ℝ} {H : Track}

def data (m : Data) (k : ℝ) (a b : Point) (s : J) : Params :=
  (k * (s:ℝ)^2, a, translate m k a b s)

theorem scale_cont (H : Track) : Continuous (scale H) :=
  continuous_subtype_val.smul (shrink_cont H)

theorem data_cont (m : Data) (k : ℝ) (a b : Point) :
    Continuous (data m k a b) := by
  have c := translate_cont m k a b
  unfold data
  exact (continuous_const.mul (continuous_subtype_val.pow 2)).prodMk
    (continuous_const.prodMk c)

theorem Sol.agree (u : Sol m k a b H)
    {f : Params → Track} (v : Branch m a 0 f) :
    ∀ᶠ s : J in 𝓝 0, scale H s = f (data m k a b s) := by
  have c := (data_cont m k a b).prodMk (scale_cont H)
  have z : (data m k a b 0, scale H 0) = (((0:ℝ),a,(0:Point)), drive m 0 a 0) := by
    rw [data,translate_zero,scale,drive_zero,show ((0:J):ℝ)=0 from rfl]
    simp
  have j : Tendsto (fun s => (data m k a b s,scale H s)) (𝓝 0)
      (𝓝 (((0:ℝ),a,(0:Point)),drive m 0 a 0)) := by
    rw [←z]
    exact c.continuousAt
  filter_upwards [j.eventually v.unique] with s hs
  exact hs (u.rescale s)

theorem universal (m : Data) (a : Point) (d : Apart a) :
    ∃ f : Params → Track, AnalyticAt ℝ f (0,a,0) ∧ f (0,a,0) = 0 ∧
      ∀ k b H, Sol m k a b H →
        ∀ᶠ s : J in 𝓝 0, scale H s = f (data m k a b s) := by
  obtain ⟨f,w⟩ := solve m (free_zero d)
  exact ⟨f,w.analytic,w.initial.trans (drive_zero m a),fun _ _ _ u => u.agree w⟩

end
end Three.TailChart
