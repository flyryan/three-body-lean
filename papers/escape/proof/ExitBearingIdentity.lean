import ExitBearingLimits

/-! Late equality of reflected and original phase paths from the chart at zero. -/
namespace Three.ExitBearing
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane SpanSpace ImpulseSieve RealPhase.Data RealPhase.Data.Frame ExitMirror
variable {n : V ℝ} {v q b : Point} {m : Data} {g s t : ℝ} {H : Track}
  {h : Params → Track}


lemma vel (n : V ℝ) (p : Sol m g v b H) (d : -3<t) :
    TailFlight.vel m g (turn n v) (reflect n H) t = turn n (TailFlight.vel m g v H t) := by
  have w := ExitMirror.moment n (R m v H) (spot t)
  rw [spot_value d] at w
  simp only [TailFlight.vel,rem n p.away p.safe p.at_zero,w,ExitMirror.force,map_sub,map_smul]

theorem fixed (p : Sol m g v b H) (a : turn n v=v) (c : turn n b=b) :
    ∀ᶠ t in atTop, turn n (pos m g v b H t)=pos m g v b H t ∧
      turn n (TailFlight.vel m g v H t)=TailFlight.vel m g v H t := by
  obtain ⟨w,d⟩ := TailChart.solve m (free_zero p.away)
  have f := solution n p
  rw [a,c] at f
  filter_upwards [end_zero d p,end_zero d f,eventually_gt_atTop (-3:ℝ)] with T u z t
  rw [u] at z
  have x := congrArg Prod.fst z
  have y := congrArg Prod.snd z
  have l := ExitMirror.along n v H (spot T)
  have k := vel n p t
  rw [a] at l k
  rw [pos_spot p t,map_smul,← l,← k]
  exact ⟨congrArg (fun s=> (T+4) • s) x.symm,y.symm⟩

end
end Three.ExitBearing
