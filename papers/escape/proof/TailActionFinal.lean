import TailActionEquation

/-! A symmetry of the limiting data fixes the tail pointwise. -/
namespace Three.TailAction
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve
variable {m : Data} {T : Point →ₗ[ℝ] Point} {v q b : Point} {g s t : ℝ} {H : Track}


lemma vel (a : Good m T) (p : Sol m g v b H) (d : -3<t) :
    TailFlight.vel m g (T v) (moveBy T H) t = T (TailFlight.vel m g v H t) := by
  have w := moment T (R m v H) (spot t)
  rw [spot_value d] at w
  simp only [TailFlight.vel,rem a p.away p.safe p.at_zero,w,a.force,map_sub,map_smul]

theorem fixed (a : Good m T) (p : Sol m g v b H) (j : T v=v) (c : T b=b) :
    ∀ᶠ t in atTop, T (pos m g v b H t)=pos m g v b H t ∧
      T (TailFlight.vel m g v H t)=TailFlight.vel m g v H t := by
  obtain ⟨w,d⟩ := TailChart.solve m (free_zero p.away)
  have f := solution a p
  rw [j,c] at f
  filter_upwards [end_zero d p,end_zero d f,eventually_gt_atTop (-3:ℝ)] with u l z t
  rw [l] at z
  have x := congrArg Prod.fst z
  have y := congrArg Prod.snd z
  have i := along T v H (spot u)
  have k := vel a p t
  rw [j] at i k
  rw [pos_spot p t,map_smul,← i,← k]
  exact ⟨congrArg (fun s=> (u+4) • s) x.symm,y.symm⟩

end
end Three.TailAction
