import TailFlightEscape

/-! A real collision-free Newtonian half-orbit, including the launch in its interior. -/
namespace Three.TailFlight
noncomputable section
open RealPhase PathForce TailKernel TailChart Filter Topology Set
variable {m : Data} {a b : Point} {k T σ d ν : ℝ} {H : Track}

def bodies (m : Data) (z : State) : Snapshot := (m.body z.1, m.body z.2)

theorem relative_bodies (m : Data) (z : State) : relative (bodies m z) = z := by
  simp [relative,bodies,m.body_pair]

theorem flight (u : Sol m k a b H) (e : Scales m k d ν) (s : σ^2=1) :
    m.CartesianMotion (times σ d ν)
      (fun t => (bodies m (run m k a b H σ d ν t)).1)
      (fun t => (bodies m (run m k a b H σ d ν t)).2) ∧
    EndShift.ray σ (times σ d ν) :=
  ⟨(ordinary u e s).lift, e.ray s⟩

theorem end_run (m : Data) (k : ℝ) (a b : Point) (H : Track) (d ν : ℝ)
    (s : σ^2=1) (t : ℝ) :
    run m k a b H σ d ν (σ*t) =
      (d • pos m k a b H ((ν/d)*t), (σ*ν) • vel m k a H ((ν/d)*t)) := by
  rw [run, straight s]

theorem escape (u : Sol m k a b H) (e : Scales m k d ν) (s : σ^2=1) (j : Edge) :
    Tendsto (fun t => dist (run m k a b H σ d ν (σ*t)).1 j) atTop atTop := by
  have c := (separation u j).comp (tendsto_id.const_mul_atTop (div_pos e.speed e.distance))
  apply (c.const_mul_atTop e.distance).congr'
  exact Eventually.of_forall fun t => by
    simp only [Function.comp_apply, id_eq, end_run m k a b H d ν s t, dist_smul, abs_of_pos e.distance]

theorem velocity (a b : Point) (H : Track) (e : Scales m k d ν) (s : σ^2=1) :
    Tendsto (fun t => (run m k a b H σ d ν (σ*t)).2) atTop (𝓝 ((σ*ν) • a)) := by
  have c := (speed m k a H).comp (tendsto_id.const_mul_atTop (div_pos e.speed e.distance))
  apply ((tendsto_const_nhds (x:=σ*ν)).smul c).congr'
  exact Eventually.of_forall fun t => by
    simp only [Function.comp_apply, id_eq, end_run m k a b H d ν s t]

end
end Three.TailFlight
