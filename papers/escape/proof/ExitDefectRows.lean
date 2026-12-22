import ExitBundleChartFinal

/-! The four additional rows required at one fixed scaled launch. -/
namespace Three.ExitDefect
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane Set ExitEntry ExitSpeed RealPhase.Data ExitWave ExitNormal RealPhase.Data.Frame
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h u : Params → Track} {F G : XY → ℝ} {X Y : XY → Point} {P : Phase}
  {I : Set ℝ} {z : ℝ → State} {p u₁ : ℝ → Triple} {w : Triple} {S : Set Snapshot}
  {d E : ℝ} {ℓ : V ℝ}


abbrev Seven := ExitPaired.Labels (Fin 4)

def rank (m : Data) (g : ℝ) (v b : Point) (h : Params → Track) :=
  ∃ M N : Fin 4 → Observe, ExitAlong.free
    (ExitBundle.readings m g v b (offset m v 1) h M N)

lemma positive (a : Scales m g d 1) : 0<g := by
  have t := m.hG
  rw [a.coupling,one_pow,mul_one] at t
  exact pos_of_mul_pos_left t a.distance.le

theorem chart (c : m.CartesianMotion I p u₁) (i : s∈I)
    (a : Scalene v) (r : Scales m g d 1) (e : Sol m g v b H)
    (k : run m g v b H 1 d 1 0=relative (p s,u₁ s))
    (j : TailChart.Branch m v (offset m v 1) h) (z : rank m g v b h) :
    ∃ x : Seven → Phase, Three.Radial.Free sc (equationsOf (Trace.arc I p u₁)) x := by
  obtain ⟨M,N,z⟩:=z
  obtain ⟨x,q⟩ := ExitBundleChart.chart e a r.distance (positive r).ne' one_ne_zero j z
  refine ⟨x, fun f l=>q f ?_⟩
  have y := ExitTransfer.exchange c.project i (TailFlight.ordinary e r (show (1:ℝ)^2=1 by norm_num))
    (show (0:ℝ)∈times 1 d 1 by norm_num [times]) k.symm (Trace.on_arc.mp l)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T n
  have v : TailFlight.factor 1 d 1 * (d*T)=T := by
    have dd:=r.distance.ne'
    rw [TailFlight.factor];field_simp
  have j : d*T ∈ times 1 d 1:=by
    change -3 < TailFlight.factor 1 d 1 * (d*T)
    rw [v];linarith
  have o := y _ j
  simp only [run,v,one_mul,one_smul] at o
  exact o

end
end Three.ExitDefect
